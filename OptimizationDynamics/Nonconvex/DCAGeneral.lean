/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.LimitSet
public import OptimizationDynamics.Nonconvex.DCAAndMajorization
public import OptimizationDynamics.Prox.FenchelConjugate
import OptimizationDynamics.Convergence.Descent.CompactKL
import OptimizationDynamics.Convergence.Descent.KLRate
import OptimizationDynamics.Foundations.Analysis.InnerProductSpace.WeakConvergence
import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinConverse
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Analysis.Calculus.Clarke
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeGraph
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace

/-!
# General Difference-of-Convex Analysis: Toland–Singer Duality, Hilbert DCA, iDCA, and KL Rates

This module deepens `OptimizationDynamics.Nonconvex.DCAAndMajorization` (`6.09`) to arbitrary real
Hilbert spaces (removing finite-dimensionality restrictions):

* **Toland–Singer duality** ([toland1979]): `toland_duality_iff_lower_bound`,
  `toland_duality_sInf_eq`, `dca_dual_monotone_sandwich`, and `dca_primal_dual_tendsto_same`.
* **Infinite-dimensional cluster-point stationarity** ([tao1997]):
  `dca_weak_cluster_stationarity_hilbert` (removes `[FiniteDimensional ℝ H]` using Eberlein–Šmulian
  weak sequential compactness of closed balls in arbitrary real Hilbert spaces) and
  `dca_cluster_stationarity_of_compact_dual`.
* **Rates and nonsmooth stationarity bridges**: `dca_strong_convexity_rate` (`O(1/N)`),
  `dc_critical_directional_ineq`, `dc_critical_mem_frechet_and_limiting`, and
  `dc_critical_mem_clarke`.
* **Inertial proximal DCA (`iDCA`)**: `IsInertialDCAStep`, `inertial_dca_lyapunov_descent`, and
  `inertial_dca_rate` (`O(1/N)` squared-step decay and summable squared steps).
* **KL convergence and exponent rates for DCA** ([tao1997], [attouch2013]):
  `dca_kl_convergence` and `dca_kl_rate_trichotomy` on arbitrary real Hilbert spaces.
-/

@[expose] public section

open Filter Finset Set Topology
open OptimizationDynamics.ConvexDuality
open OptimizationDynamics.Prox
open OptimizationDynamics.VariationalAnalysis
open scoped InnerProductSpace

namespace OptimizationDynamics

section TolandDuality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Toland–Singer lower-bound duality principle** ([toland1979]): when `h` matches its
biconjugate on `s` over `t` and `gConj, hConj` realize `fenchelConjugateOn` on `t`, a real number
`lb` lower-bounds `g x - h x` on `s` iff it lower-bounds `hConj y - gConj y` on `t`. This
differs from [toland1979] Theorem 2.2 by stating the duality directly via `fenchelConjugateOn` in
real Hilbert spaces. -/
@[main_result, cite toland1979 "Theorem 2.2, Toland-Singer DC duality principle"
    (relation := adapted)]
theorem toland_duality_iff_lower_bound {g h gConj hConj : H → ℝ} {s t : Set H} {lb : ℝ}
    (h_biconj : ∀ x ∈ s, (h x : EReal) = ⨆ y ∈ t, ((⟪y, x⟫_ℝ - hConj y : ℝ) : EReal))
    (hg_conj : ∀ y ∈ t, fenchelConjugateOn g s (innerSL ℝ y) = (gConj y : EReal)) :
    (∀ x ∈ s, lb ≤ g x - h x) ↔ (∀ y ∈ t, lb ≤ hConj y - gConj y) := by
  constructor
  · intro hprimal y hy
    have hle : gConj y ≤ hConj y - lb := by
      have hf : fenchelConjugateOn g s (innerSL ℝ y) ≤ ((hConj y - lb : ℝ) : EReal) := by
        refine fenchelConjugateOn_le_coe_iff.mpr fun x hx ↦ ?_
        have hhx : ((⟪y, x⟫_ℝ - hConj y : ℝ) : EReal) ≤ (h x : EReal) := by
          rw [h_biconj x hx]
          exact le_iSup_of_le y (le_iSup_of_le hy le_rfl)
        rw [EReal.coe_le_coe_iff] at hhx
        simp only [innerSL_apply_apply]
        linarith [hprimal x hx]
      rw [hg_conj y hy, EReal.coe_le_coe_iff] at hf
      exact hf
    linarith
  · intro hdual x hx
    have hsup : ⨆ y ∈ t, ((⟪y, x⟫_ℝ - hConj y : ℝ) : EReal) ≤ ((g x - lb : ℝ) : EReal) := by
      refine iSup₂_le fun y hy ↦ ?_
      rw [EReal.coe_le_coe_iff]
      have hfy := apply_sub_le_fenchelConjugateOn (f := g) (u := innerSL ℝ y) hx
      rw [hg_conj y hy, EReal.coe_le_coe_iff] at hfy
      simp only [innerSL_apply_apply] at hfy
      linarith [hdual y hy]
    rw [← h_biconj x hx, EReal.coe_le_coe_iff] at hsup
    linarith

/-- **Toland–Singer infimum equality** ([toland1979]): primal DC infimum equals dual DC infimum
with zero duality gap. This differs from [toland1979] Theorem 2.2 by stating the zero-gap equality
directly via `fenchelConjugateOn` for real-valued conjugates in arbitrary real Hilbert spaces. -/
@[main_result, cite toland1979 "Theorem 2.2, zero duality gap for DC problems"
    (relation := adapted)]
theorem toland_duality_sInf_eq {g h gConj hConj : H → ℝ} {s t : Set H}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (h_biconj : ∀ x ∈ s, (h x : EReal) = ⨆ y ∈ t, ((⟪y, x⟫_ℝ - hConj y : ℝ) : EReal))
    (hg_conj : ∀ y ∈ t, fenchelConjugateOn g s (innerSL ℝ y) = (gConj y : EReal))
    (hbb : BddBelow ((fun x ↦ g x - h x) '' s)) :
    sInf ((fun x ↦ g x - h x) '' s) = sInf ((fun y ↦ hConj y - gConj y) '' t) := by
  have hbb_dual : BddBelow ((fun y ↦ hConj y - gConj y) '' t) := by
    obtain ⟨lb, hlb⟩ := hbb
    refine ⟨lb, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ((toland_duality_iff_lower_bound (lb := lb) h_biconj hg_conj).mp
      fun x hx ↦ hlb ⟨x, hx, rfl⟩) y hy
  refine le_antisymm ?_ ?_
  · refine le_csInf (ht.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ((toland_duality_iff_lower_bound (lb := sInf ((fun u ↦ g u - h u) '' s))
      h_biconj hg_conj).mp fun x hx ↦ csInf_le hbb ⟨x, hx, rfl⟩) y hy
  · refine le_csInf (hs.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ((toland_duality_iff_lower_bound (lb := sInf ((fun v ↦ hConj v - gConj v) '' t))
      h_biconj hg_conj).mpr fun y hy ↦ csInf_le hbb_dual ⟨y, hy, rfl⟩) x hx

/-- **Primal–dual monotone sandwich for DCA** ([tao1997], [toland1979]): along any
`IsDCASequence g h s x y`, the Fenchel conjugate differences interleave with primal objective
values: `g(x_{k+1}) - h(x_{k+1}) ≤ h*(y_k) - g*(y_k) ≤ g(x_k) - h(x_k)`. This differs from [tao1997]
Section 3 by using `fenchelConjugateOn` on arbitrary real Hilbert spaces. -/
@[main_result, cite tao1997 "Section 3, primal-dual DCA descent sandwich" (relation := adapted)]
theorem dca_dual_monotone_sandwich {g h : H → ℝ} {s : Set H} {x y : ℕ → H}
    (hdca : IsDCASequence g h s x y) (k : ℕ) :
    let hStar := fenchelConjugateOn h s (innerSL ℝ (y k))
    let gStar := fenchelConjugateOn g s (innerSL ℝ (y k))
    ∃ hVal gVal : ℝ,
      hStar = (hVal : EReal) ∧ gStar = (gVal : EReal) ∧
        g (x (k + 1)) - h (x (k + 1)) ≤ hVal - gVal ∧
        hVal - gVal ≤ g (x k) - h (x k) := by
  obtain ⟨hy_h, hy_g⟩ := hdca k
  have hh_eq := (mem_subdifferentialOn_iff_fenchelConjugateOn_eq.mp hy_h).2
  have hg_eq := (mem_subdifferentialOn_iff_fenchelConjugateOn_eq.mp hy_g).2
  refine ⟨⟪y k, x k⟫_ℝ - h (x k), ⟪y k, x (k + 1)⟫_ℝ - g (x (k + 1)), hh_eq, hg_eq, ?_, ?_⟩
  · have := hy_h.2 (x (k + 1)) hy_g.1
    rw [inner_sub_right] at this
    linarith
  · have := hy_g.2 (x k) hy_h.1
    rw [inner_sub_right] at this
    linarith

/-- When a DCA trajectory is bounded below, the primal values `g (x k) - h (x k)` and the dual
conjugate values `h*(y k) - g*(y k)` converge monotonically to the **exact same finite limit**.
This differs from [tao1997] Section 3 by using `fenchelConjugateOn` in arbitrary Hilbert spaces. -/
@[cite tao1997 "Section 3, equality of primal and dual DCA limits" (relation := adapted)]
theorem dca_primal_dual_tendsto_same {g h : H → ℝ} {s : Set H} {x y : ℕ → H} {lb : ℝ}
    (hdca : IsDCASequence g h s x y) (hlb : ∀ z ∈ s, lb ≤ g z - h z) :
    ∃ (pLim : ℝ) (hVal gVal : ℕ → ℝ),
      (∀ k, fenchelConjugateOn h s (innerSL ℝ (y k)) = (hVal k : EReal)) ∧
      (∀ k, fenchelConjugateOn g s (innerSL ℝ (y k)) = (gVal k : EReal)) ∧
      Tendsto (fun k ↦ g (x k) - h (x k)) atTop (𝓝 pLim) ∧
      Tendsto (fun k ↦ hVal k - gVal k) atTop (𝓝 pLim) := by
  choose hVal gVal hh hg hlow hup using fun k ↦ dca_dual_monotone_sandwich hdca k
  have hanti : Antitone (fun k ↦ g (x k) - h (x k)) := antitone_nat_of_succ_le fun k ↦
    dca_monotone_descent hdca k
  have hbb : BddBelow (range fun k ↦ g (x k) - h (x k)) :=
    ⟨lb, by rintro _ ⟨k, rfl⟩; exact hlb (x k) (hdca k).1.1⟩
  let pLim := ⨅ k, (g (x k) - h (x k))
  have hp_tend : Tendsto (fun k ↦ g (x k) - h (x k)) atTop (𝓝 pLim) :=
    tendsto_atTop_ciInf hanti hbb
  have hd_tend : Tendsto (fun k ↦ hVal k - gVal k) atTop (𝓝 pLim) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (hp_tend.comp (tendsto_add_atTop_nat 1)) hp_tend hlow hup
  exact ⟨pLim, hVal, gVal, hh, hg, hp_tend, hd_tend⟩

end TolandDuality

section InfiniteDimDCA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma mem_subdifferentialOn_of_weak_dual_tendsto [CompleteSpace H] {f : H → ℝ} {s : Set H}
    {x y : ℕ → H} {xBar yBar : H}
    (hs_closed : IsClosed s) (hf_cont : ContinuousOn f s)
    (hmem : ∀ k, y k ∈ subdifferentialOn f s (x k))
    (hx : Tendsto x atTop (𝓝 xBar))
    (hy : Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H yBar))) :
    yBar ∈ subdifferentialOn f s xBar := by
  have hx_mem : ∀ k, x k ∈ s := fun k ↦ (hmem k).1
  have hxBar_mem : xBar ∈ s := hs_closed.mem_of_tendsto hx (Eventually.of_forall hx_mem)
  obtain ⟨M, hM⟩ := (isBounded_range_of_tendsto_toWeakSpace hy).exists_norm_le
  refine ⟨hxBar_mem, fun z hz ↦ ?_⟩
  have hf_x : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)) :=
    (hf_cont xBar hxBar_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hx, Eventually.of_forall hx_mem⟩)
  have hinner_const : Tendsto (fun k ↦ ⟪y k, z - xBar⟫_ℝ) atTop (𝓝 ⟪yBar, z - xBar⟫_ℝ) :=
    (tendsto_toWeakSpace_iff_forall_tendsto_inner.mp hy) (z - xBar)
  have hinner_err : Tendsto (fun k ↦ ⟪y k, xBar - x k⟫_ℝ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdx : Tendsto (fun k ↦ ‖xBar - x k‖) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k ↦ xBar - x k) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := xBar)).sub hx
      simpa only [norm_zero] using hsub.norm
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using hdx.const_mul (max M 0))
    calc ‖⟪y k, xBar - x k⟫_ℝ‖
        ≤ ‖y k‖ * ‖xBar - x k‖ := norm_inner_le_norm _ _
      _ ≤ max M 0 * ‖xBar - x k‖ :=
          mul_le_mul_of_nonneg_right ((hM _ ⟨k, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _)
  have hinner : Tendsto (fun k ↦ ⟪y k, z - x k⟫_ℝ) atTop (𝓝 ⟪yBar, z - xBar⟫_ℝ) := by
    have hadd := hinner_const.add hinner_err
    rw [add_zero] at hadd
    refine hadd.congr fun k ↦ ?_
    rw [← inner_add_right]
    congr 1; abel
  exact le_of_tendsto (hf_x.add hinner) (Eventually.of_forall fun k ↦ (hmem k).2 z hz)

/-- **Infinite-dimensional Hilbert DCA cluster-point stationarity** ([tao1997], Theorem 3.7):
removes `[FiniteDimensional ℝ H]` completely using weak sequential compactness of closed balls in
arbitrary complete real Hilbert spaces (Banach–Alaoglu / Eberlein–Šmulian).
This differs from [tao1997] Theorem 3.7 and `dca_cluster_stationarity` by holding in arbitrary
infinite-dimensional real Hilbert spaces without finite dimensionality. -/
@[main_result, cite tao1997 "Theorem 3.7, infinite-dimensional Hilbert DCA stationarity"
    (relation := adapted)]
theorem dca_weak_cluster_stationarity_hilbert [CompleteSpace H] {g h : H → ℝ} {s : Set H}
    {x y : ℕ → H} {xBar : H} {φ : ℕ → ℕ} {R : ℝ}
    (hs_closed : IsClosed s) (hg_cont : ContinuousOn g s) (hh_cont : ContinuousOn h s)
    (hdca : IsDCASequence g h s x y)
    (hx_sub : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xBar))
    (hx1_sub : Tendsto (fun k ↦ x (φ k + 1)) atTop (𝓝 xBar))
    (hy_bdd : ∀ k, ‖y (φ k)‖ ≤ R) :
    ∃ yBar : H, yBar ∈ subdifferentialOn g s xBar ∧ yBar ∈ subdifferentialOn h s xBar := by
  have hcomp : IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) (max R 0)) :=
    NormedSpace.IsReflexive.isCompact_toWeakSpace_closedBall (0 : H) (max R 0)
  have hseq : IsSeqCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) (max R 0)) :=
    WeakSpace.isCompact_iff_isSeqCompact.mp hcomp
  have hy_in : ∀ k, toWeakSpace ℝ H (y (φ k)) ∈
      toWeakSpace ℝ H '' Metric.closedBall (0 : H) (max R 0) := fun k ↦
    ⟨y (φ k), by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hy_bdd k).trans (le_max_left ..), rfl⟩
  obtain ⟨w, ⟨yBar, _, rfl⟩, ψ, hψ_mono, hψ_tend⟩ := hseq.subseq_of_frequently_in
    (Frequently.of_forall hy_in)
  have hy_g := mem_subdifferentialOn_of_weak_dual_tendsto hs_closed hg_cont
    (fun k ↦ (hdca (φ (ψ k))).2) (hx1_sub.comp hψ_mono.tendsto_atTop) hψ_tend
  have hy_h := mem_subdifferentialOn_of_weak_dual_tendsto hs_closed hh_cont
    (fun k ↦ (hdca (φ (ψ k))).1) (hx_sub.comp hψ_mono.tendsto_atTop) hψ_tend
  exact ⟨yBar, hy_g, hy_h⟩

/-- **Normed-space DCA cluster-point stationarity** when dual iterates lie in a compact set `K`
(no finite dimensionality or completeness required). This differs from [tao1997] Theorem 3.7 by
replacing finite dimensionality with explicit dual compactness. -/
@[cite tao1997 "Theorem 3.7, compact-dual DCA stationarity" (relation := adapted)]
theorem dca_cluster_stationarity_of_compact_dual [CompleteSpace H] {g h : H → ℝ} {s K : Set H}
    {x y : ℕ → H} {xBar : H} {φ : ℕ → ℕ}
    (hs_closed : IsClosed s) (hg_cont : ContinuousOn g s) (hh_cont : ContinuousOn h s)
    (hK : IsCompact K) (hdca : IsDCASequence g h s x y)
    (hx_sub : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xBar))
    (hx1_sub : Tendsto (fun k ↦ x (φ k + 1)) atTop (𝓝 xBar))
    (hy_in : ∀ k, y (φ k) ∈ K) :
    ∃ yBar ∈ K, yBar ∈ subdifferentialOn g s xBar ∧ yBar ∈ subdifferentialOn h s xBar := by
  obtain ⟨yBar, hyBar_K, ψ, hψ_mono, hψ_tend⟩ :=
    hK.isSeqCompact.subseq_of_frequently_in (Frequently.of_forall hy_in)
  have hy_g := mem_subdifferentialOn_of_weak_dual_tendsto hs_closed hg_cont
    (fun k ↦ (hdca (φ (ψ k))).2) (hx1_sub.comp hψ_mono.tendsto_atTop) hψ_tend.toWeakSpace
  have hy_h := mem_subdifferentialOn_of_weak_dual_tendsto hs_closed hh_cont
    (fun k ↦ (hdca (φ (ψ k))).1) (hx_sub.comp hψ_mono.tendsto_atTop) hψ_tend.toWeakSpace
  exact ⟨yBar, hyBar_K, hy_g, hy_h⟩

/-- **`O(1/N)` best-iterate squared-step rate for strongly convex DCA** ([tao1997]): in any real
Hilbert space, when `0 < μg + μh` and `g - h` is bounded below by `lb` on `s`. This differs from
[tao1997] Section 3 by exposing the explicit `O(1/N)` constant in arbitrary Hilbert spaces. -/
@[main_result, cite tao1997 "Section 3, O(1/N) squared-step rate for strongly convex DCA"
    (relation := adapted)]
theorem dca_strong_convexity_rate {g h : H → ℝ} {s : Set H} {x y : ℕ → H} {μg μh lb : ℝ} {N : ℕ}
    (hN : 0 < N) (hs : Convex ℝ s) (hg : StrongConvexOn s μg g) (hh : StrongConvexOn s μh h)
    (hμ : 0 < μg + μh) (hdca : IsDCASequence g h s x y)
    (hlb : ∀ z ∈ s, lb ≤ g z - h z) :
    ∃ k < N, ‖x (k + 1) - x k‖ ^ 2 ≤
      2 * ((g (x 0) - h (x 0)) - lb) / ((μg + μh) * (N : ℝ)) := by
  have hc_pos : 0 < (μg + μh) / 2 := half_pos hμ
  have hdec := dca_sufficient_decrease hs hg hh hdca
  have hsum : ((μg + μh) / 2) * ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 ≤
      (g (x 0) - h (x 0)) - lb := by
    rw [Finset.mul_sum]
    have htel (n : ℕ) : ∑ k ∈ Finset.range n,
        ((g (x k) - h (x k)) - (g (x (k + 1)) - h (x (k + 1)))) =
        (g (x 0) - h (x 0)) - (g (x n) - h (x n)) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    calc ∑ k ∈ Finset.range N, ((μg + μh) / 2) * ‖x (k + 1) - x k‖ ^ 2
        ≤ ∑ k ∈ Finset.range N, ((g (x k) - h (x k)) - (g (x (k + 1)) - h (x (k + 1)))) :=
          Finset.sum_le_sum fun k _ ↦ hdec k
      _ = (g (x 0) - h (x 0)) - (g (x N) - h (x N)) := htel N
      _ ≤ (g (x 0) - h (x 0)) - lb := sub_le_sub_left (hlb (x N) (hdca N).1.1) _
  by_contra hno
  push Not at hno
  have hgt : ∑ _ ∈ Finset.range N, 2 * ((g (x 0) - h (x 0)) - lb) / ((μg + μh) * (N : ℝ)) <
      ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩ fun k hk ↦
      hno k (Finset.mem_range.mp hk)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgt
  have hmul := mul_lt_mul_of_pos_left hgt hc_pos
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcancel : ((μg + μh) / 2) *
      ((N : ℝ) * (2 * ((g (x 0) - h (x 0)) - lb) / ((μg + μh) * (N : ℝ)))) =
      (g (x 0) - h (x 0)) - lb := by
    field_simp [hμ.ne', hNne]
  linarith

/-- **Nonsmooth DC directional-derivative lower bounds**: if `y ∈ ∂g(x) ∩ ∂h(x)` on `s`, `t > 0`,
and `x + t • d ∈ s`, then `⟪y, d⟫_ℝ` lower-bounds both forward difference quotients of `g` and `h`
along `d`. -/
@[folklore]
theorem dc_critical_directional_ineq {g h : H → ℝ} {s : Set H} {x y d : H} {t : ℝ}
    (ht : 0 < t) (hg_sub : y ∈ subdifferentialOn g s x) (hh_sub : y ∈ subdifferentialOn h s x)
    (hmem : x + t • d ∈ s) :
    ⟪y, d⟫_ℝ ≤ (g (x + t • d) - g x) / t ∧ ⟪y, d⟫_ℝ ≤ (h (x + t • d) - h x) / t := by
  have hg := hg_sub.2 (x + t • d) hmem
  have hh := hh_sub.2 (x + t • d) hmem
  have hsub : x + t • d - x = t • d := by abel
  rw [hsub, inner_smul_right] at hg hh
  constructor <;> (rw [le_div_iff₀ ht]; linarith)

/-- **Fréchet, limiting, and Clarke stationarity bridge for DC critical points**: when
`y ∈ subdifferentialOn g univ x` and `h` has Fréchet gradient `y` at `x`, then `0` lies in the
Fréchet, norm-limiting, and Clarke subdifferentials of `g - h` at `x`. This differs from [tao1997]
Section 3 by connecting DC criticality to all three shared nonsmooth subdifferentials. -/
@[main_result, cite tao1997 "Section 3, DC criticality implies Fréchet and limiting stationarity"
    (relation := adapted)]
theorem dc_critical_mem_frechet_and_limiting {g h : H → ℝ} {x y : H}
    (hg_sub : y ∈ subdifferentialOn g Set.univ x)
    (hh_deriv : HasFDerivAt h (innerSL ℝ y) x) :
    (0 : StrongDual ℝ H) ∈ frechetSubdiff (fun z ↦ ((g z - h z : ℝ) : EReal)) x ∧
      (0 : StrongDual ℝ H) ∈ limitingSubdiff (fun z ↦ ((g z - h z : ℝ) : EReal)) x ∧
      (0 : StrongDual ℝ H) ∈ clarkeSubdiff (fun z ↦ g z - h z) x := by
  have hy_frechet : innerSL ℝ y ∈ frechetSubdiff (fun z ↦ (g z : EReal)) x := by
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ Eventually.of_forall fun z ↦ ?_⟩
    rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
    have hsub := hg_sub.2 z (Set.mem_univ z)
    simp only [innerSL_apply_apply]
    linarith [mul_nonneg hε.le (norm_nonneg (z - x))]
  have hneg : HasFDerivAt (fun z ↦ -h z) (-(innerSL ℝ y)) x := hh_deriv.neg
  have h0_f : (0 : StrongDual ℝ H) ∈ frechetSubdiff (fun z ↦ ((g z - h z : ℝ) : EReal)) x := by
    have heq : (fun z ↦ ((g z - h z : ℝ) : EReal)) =
        (fun z ↦ (g z : EReal) + ((-h z : ℝ) : EReal)) := by
      funext z; rw [sub_eq_add_neg, EReal.coe_add]
    rw [heq, mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hneg]
    simpa only [sub_neg_eq_add, zero_add] using hy_frechet
  have h0_l : (0 : StrongDual ℝ H) ∈ limitingSubdiff (fun z ↦ ((g z - h z : ℝ) : EReal)) x :=
    frechetSubdiff_subset_limitingSubdiff _ _ h0_f
  have h0_c : (0 : StrongDual ℝ H) ∈ clarkeSubdiff (fun z ↦ g z - h z) x :=
    limitingSubdiff_coe_subset_clarkeSubdiff (fun z ↦ g z - h z) x h0_l
  exact ⟨h0_f, h0_l, h0_c⟩

end InfiniteDimDCA

section InertialDCAAndKL

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One **inertial proximal DCA (`iDCA`)** step for `g - h` on `s` with proximal parameter `ρ > 0`
and extrapolation weight `β : ℝ`:
`y ∈ ∂h(x)` and `y + ρ • (x + β • (x - xPrev) - x') ∈ ∂g(x')`. -/
def IsInertialDCAStep (g h : H → ℝ) (s : Set H) (ρ β : ℝ) (xPrev x x' y : H) : Prop :=
  y ∈ subdifferentialOn h s x ∧
    y + ρ • (x + β • (x - xPrev) - x') ∈ subdifferentialOn g s x'

/-- **Inertial proximal DCA Lyapunov decrease**: for convex `s`, `μg`-strongly convex `g`,
`μh`-strongly convex `h`, `ρ > 0`, and extrapolation weight `β : ℝ`, the augmented energy
`Ψ(x, xPrev) := (g x - h x) + (ρ * |β| / 2) * ‖x - xPrev‖²` satisfies
`((ρ * (1 - 2 * |β|) + μg + μh) / 2) * ‖x' - x‖² ≤ Ψ(x, xPrev) - Ψ(x', x)`. This differs from
[tao1997] Section 3 by incorporating proximal extrapolation in arbitrary real Hilbert spaces. -/
@[main_result, cite tao1997 "Section 3, inertial proximal DCA Lyapunov decrease"
    (relation := adapted)]
theorem inertial_dca_lyapunov_descent {g h : H → ℝ} {s : Set H} {ρ β μg μh : ℝ}
    {xPrev x x' y : H}
    (hρ : 0 < ρ) (hs : Convex ℝ s) (hg : StrongConvexOn s μg g) (hh : StrongConvexOn s μh h)
    (hstep : IsInertialDCAStep g h s ρ β xPrev x x' y) :
    let lyap (u v : H) := (g u - h u) + (ρ * |β| / 2) * ‖u - v‖ ^ 2
    ((ρ * (1 - 2 * |β|) + μg + μh) / 2) * ‖x' - x‖ ^ 2 ≤ lyap x xPrev - lyap x' x := by
  obtain ⟨hy_h, hy_g⟩ := hstep
  have hh_i := subdifferentialOn_strongConvex_ineq hs hh hy_h x' hy_g.1
  have hg_i := subdifferentialOn_strongConvex_ineq hs hg hy_g x hy_h.1
  rw [← neg_sub x' x, inner_neg_right, norm_neg, inner_add_left, inner_smul_left,
    RCLike.conj_to_real] at hg_i
  have hexp : ⟪x + β • (x - xPrev) - x', x' - x⟫_ℝ =
      -‖x' - x‖ ^ 2 + β * ⟪x - xPrev, x' - x⟫_ℝ := by
    have hsplit : x + β • (x - xPrev) - x' = -(x' - x) + β • (x - xPrev) := by abel
    rw [hsplit, inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq,
      inner_smul_left, RCLike.conj_to_real]
  have hcs : β * ⟪x - xPrev, x' - x⟫_ℝ ≤ |β| * (‖x - xPrev‖ * ‖x' - x‖) := by
    calc β * ⟪x - xPrev, x' - x⟫_ℝ
        ≤ |β * ⟪x - xPrev, x' - x⟫_ℝ| := le_abs_self _
      _ = |β| * |⟪x - xPrev, x' - x⟫_ℝ| := abs_mul _ _
      _ ≤ |β| * (‖x - xPrev‖ * ‖x' - x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  have ham : ‖x - xPrev‖ * ‖x' - x‖ ≤ (1 / 2 : ℝ) * (‖x - xPrev‖ ^ 2 + ‖x' - x‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x - xPrev‖ - ‖x' - x‖)]
  have hcross : ρ * (β * ⟪x - xPrev, x' - x⟫_ℝ) ≤
      (ρ * |β| / 2) * (‖x - xPrev‖ ^ 2 + ‖x' - x‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left ham (mul_nonneg hρ.le (abs_nonneg β))
    have h2 := mul_le_mul_of_nonneg_left hcs hρ.le
    linarith
  have hρ_exp : ρ * ⟪x + β • (x - xPrev) - x', x' - x⟫_ℝ =
      -ρ * ‖x' - x‖ ^ 2 + ρ * (β * ⟪x - xPrev, x' - x⟫_ℝ) := by
    rw [hexp]; ring
  have hcomb : ((2 * ρ - 2 * ρ * |β| + μg + μh) / 2) * ‖x' - x‖ ^ 2 ≤
      ((g x - h x) + (ρ * |β| / 2) * ‖x - xPrev‖ ^ 2) -
        ((g x' - h x') + (ρ * |β| / 2) * ‖x' - x‖ ^ 2) := by
    linarith [hh_i, hg_i, hρ_exp, hcross]
  have hcoeff : ((ρ * (1 - 2 * |β|) + μg + μh) / 2) ≤ ((2 * ρ - 2 * ρ * |β| + μg + μh) / 2) := by
    linarith [hρ.le]
  dsimp only
  exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)).trans hcomb

/-- **`O(1/N)` best-iterate squared-step rate for inertial proximal DCA** on arbitrary real Hilbert
spaces when `0 < ρ * (1 - 2 * |β|) + μg + μh` and `g - h` is bounded below on `s`. This differs from
[tao1997] Section 3 by adding proximal inertia in arbitrary real Hilbert spaces. -/
@[cite tao1997 "Section 3, O(1/N) squared-step rate for inertial DCA" (relation := adapted)]
theorem inertial_dca_rate {g h : H → ℝ} {s : Set H} {ρ β μg μh lb : ℝ}
    {x y : ℕ → H} {N : ℕ}
    (hN : 0 < N) (hρ : 0 < ρ) (hs : Convex ℝ s)
    (hg : StrongConvexOn s μg g) (hh : StrongConvexOn s μh h)
    (hpos : 0 < ρ * (1 - 2 * |β|) + μg + μh)
    (hstep : ∀ n, IsInertialDCAStep g h s ρ β (match n with | 0 => x 0 | k + 1 => x k)
      (x n) (x (n + 1)) (y n))
    (hlb : ∀ z ∈ s, lb ≤ g z - h z) :
    ∃ k < N, ‖x (k + 1) - x k‖ ^ 2 ≤
      2 * ((g (x 0) - h (x 0)) - lb) / ((ρ * (1 - 2 * |β|) + μg + μh) * (N : ℝ)) := by
  let a : ℝ := (ρ * (1 - 2 * |β|) + μg + μh) / 2
  have ha : 0 < a := half_pos hpos
  let xPrev : ℕ → H := fun n ↦ match n with | 0 => x 0 | k + 1 => x k
  let lyap : ℕ → ℝ := fun n ↦ (g (x n) - h (x n)) + (ρ * |β| / 2) * ‖x n - xPrev n‖ ^ 2
  have hdec (n : ℕ) : a * ‖x (n + 1) - x n‖ ^ 2 ≤ lyap n - lyap (n + 1) :=
    inertial_dca_lyapunov_descent hρ hs hg hh (hstep n)
  have hlyap0 : lyap 0 = g (x 0) - h (x 0) := by simp [lyap, xPrev]
  have hlyapN : lb ≤ lyap N := by
    dsimp only [lyap]
    have hnn : 0 ≤ (ρ * |β| / 2) * ‖x N - xPrev N‖ ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg hρ.le (abs_nonneg β)) two_pos.le) (sq_nonneg _)
    linarith [hlb (x N) (hstep N).1.1]
  have hsum : a * ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 ≤ (g (x 0) - h (x 0)) - lb := by
    rw [Finset.mul_sum]
    have htel (n : ℕ) : ∑ k ∈ Finset.range n, (lyap k - lyap (k + 1)) = lyap 0 - lyap n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    calc ∑ k ∈ Finset.range N, a * ‖x (k + 1) - x k‖ ^ 2
        ≤ ∑ k ∈ Finset.range N, (lyap k - lyap (k + 1)) := Finset.sum_le_sum fun k _ ↦ hdec k
      _ = lyap 0 - lyap N := htel N
      _ ≤ (g (x 0) - h (x 0)) - lb := by linarith
  by_contra hno
  push Not at hno
  have hgt : ∑ _ ∈ Finset.range N,
      2 * ((g (x 0) - h (x 0)) - lb) / ((ρ * (1 - 2 * |β|) + μg + μh) * (N : ℝ)) <
      ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩ fun k hk ↦
      hno k (Finset.mem_range.mp hk)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgt
  have hmul := mul_lt_mul_of_pos_left hgt ha
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcancel : a * ((N : ℝ) *
      (2 * ((g (x 0) - h (x 0)) - lb) / ((ρ * (1 - 2 * |β|) + μg + μh) * (N : ℝ)))) =
      (g (x 0) - h (x 0)) - lb := by
    dsimp [a]; field_simp [hpos.ne', hNne]
  linarith

/-- **Global KL convergence of DCA** ([tao1997], [attouch2013]) on arbitrary real Hilbert spaces
(no finite dimensionality required): when `h` has `Lh`-Lipschitz gradient `∇h` (so
`∇h(x_k) - ∇h(x_{k+1}) ∈ frechetSubdiff (g - h) (x_{k+1})` gives the standard new-iterate relative
error) and `0 < μg + μh`. This differs from [attouch2013] Theorem 2.9 by specializing to DCA with
derived gradient-difference residuals in arbitrary real Hilbert spaces. -/
@[main_result, cite attouch2013 "Theorem 2.9, KL finite-length convergence of DCA"
    (relation := adapted)]
theorem dca_kl_convergence {g h : H → ℝ} {gradH : H → H} {x : ℕ → H}
    {μg μh Lh : ℝ} {K : Set H}
    (hg : StrongConvexOn Set.univ μg g) (hh : StrongConvexOn Set.univ μh h)
    (hμ : 0 < μg + μh) (hLh : 0 < Lh)
    (hK : IsCompact K) (hxK : ∀ᶠ n in atTop, x n ∈ K)
    (hg_cont : Continuous g) (hh_cont : Continuous h)
    (hderiv : ∀ z, HasFDerivAt h (innerSL ℝ (gradH z)) z)
    (hLip : ∀ u v, ‖gradH u - gradH v‖ ≤ Lh * ‖u - v‖)
    (hdca : IsDCASequence g h Set.univ x (fun k ↦ gradH (x k)))
    (hkl : ∀ z, (0 : StrongDual ℝ H) ∈ limitingSubdiff (fun u ↦ ((g u - h u : ℝ) : EReal)) z →
      HasLocalSubdiffKLAt (fun u ↦ ((g u - h u : ℝ) : EReal)) z) :
    Summable (fun n ↦ dist (x n) (x (n + 1))) ∧
      ∃ z ∈ trajectoryLimitSet atTop (fun n ↦ x (n + 1)),
        Tendsto x atTop (𝓝 z) ∧
        (0 : StrongDual ℝ H) ∈ limitingSubdiff (fun u ↦ ((g u - h u : ℝ) : EReal)) z ∧
        Tendsto (fun n ↦ g (x n) - h (x n)) atTop (𝓝 (g z - h z)) := by
  let φ : H → EReal := fun u ↦ ((g u - h u : ℝ) : EReal)
  have hmem_res (n : ℕ) :
      innerSL ℝ (gradH (x n) - gradH (x (n + 1))) ∈ limitingSubdiff φ (x (n + 1)) := by
    have hy_f : innerSL ℝ (gradH (x n)) ∈ frechetSubdiff (fun z ↦ (g z : EReal)) (x (n + 1)) := by
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ Eventually.of_forall fun z ↦ ?_⟩
      rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
      have hsub := (hdca n).2.2 z (Set.mem_univ z)
      simp only [innerSL_apply_apply]
      linarith [mul_nonneg hε.le (norm_nonneg (z - x (n + 1)))]
    have heq : φ = (fun z ↦ (g z : EReal) + ((-h z : ℝ) : EReal)) := by
      funext z; dsimp [φ]; rw [sub_eq_add_neg, ← EReal.coe_neg]
    have hreg : innerSL ℝ (gradH (x n) - gradH (x (n + 1))) ∈ frechetSubdiff φ (x (n + 1)) := by
      rw [heq]
      refine (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
        (f := fun z ↦ (g z : EReal)) (g := fun z ↦ -h z) (hderiv (x (n + 1))).neg).mpr ?_
      simpa only [sub_neg_eq_add, map_sub, sub_add_cancel] using hy_f
    exact frechetSubdiff_subset_limitingSubdiff _ _ hreg
  have hnorm_res (n : ℕ) :
      ‖innerSL ℝ (gradH (x n) - gradH (x (n + 1)))‖ ≤ Lh * dist (x n) (x (n + 1)) := by
    rw [innerSL_apply_norm, dist_eq_norm]
    exact hLip (x n) (x (n + 1))
  have hdec (n : ℕ) :
      ((μg + μh) / 2) * dist (x n) (x (n + 1)) ^ 2 ≤
        (φ (x n)).toReal - (φ (x (n + 1))).toReal := by
    have h := dca_sufficient_decrease convex_univ hg hh hdca n
    rw [← dist_eq_norm, dist_comm] at h
    exact h
  let u : ℕ → H := fun n ↦ x (n + 1)
  let ξ : ℕ → StrongDual ℝ H := fun n ↦ innerSL ℝ (gradH (x n) - gradH (x (n + 1)))
  have hseq : ∀ (z : H) (σ : ℕ → ℕ), StrictMono σ → Tendsto (u ∘ σ) atTop (𝓝 z) →
      φ z ≠ ⊥ ∧ φ z ≠ ⊤ ∧ Tendsto (fun j ↦ (φ (u (σ j))).toReal) atTop (𝓝 (φ z).toReal) :=
    fun z σ _ hlim ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, by
      change Tendsto (fun j ↦ g (x (σ j + 1)) - h (x (σ j + 1))) atTop (𝓝 (g z - h z))
      exact ((hg_cont.sub hh_cont).tendsto z).comp hlim⟩
  obtain ⟨⟨cLim, hcLim, hconst⟩, _, hsum_u, z, hz, hlim_u, hcrit⟩ :=
    subdiffKL_critical_convergence_of_compact_descent (φ := φ) (x := u) (ξ := ξ)
      hK ((tendsto_add_atTop_nat 1).eventually hxK) (half_pos hμ) hLh hmem_res
      (fun n ↦ hdec (n + 1)) (fun n ↦ hnorm_res (n + 1)) hseq hkl
  have hlim : Tendsto x atTop (𝓝 z) := (tendsto_add_atTop_iff_nat 1).mp hlim_u
  have hsum : Summable (fun n ↦ dist (x n) (x (n + 1))) := (summable_nat_add_iff 1).mp hsum_u
  have hcEq : cLim = g z - h z := by
    have := hconst z hz
    dsimp [φ] at this
    exact EReal.coe_injective this.symm
  refine ⟨hsum, z, hz, hlim, hcrit, ?_⟩
  rw [← hcEq]
  simpa only [φ, EReal.toReal_coe] using (tendsto_add_atTop_iff_nat 1).mp hcLim

/-- **KL exponent rate trichotomy for DCA** ([tao1997], [attouch2013]) on arbitrary real Hilbert
spaces: finite termination at `θ = 0`, geometric distance decay for `θ ∈ (0, 1/2]`, and
polynomial `O(n^{-(1-θ)/(2θ-1)})` decay for `θ ∈ (1/2, 1)`. This differs from [attouch2013]
Theorem 2.9 by establishing the full exponent trichotomy for DCA in real Hilbert spaces. -/
@[main_result, cite attouch2013 "Theorem 2.9, DCA KL exponent convergence rates"
    (relation := adapted)]
theorem dca_kl_rate_trichotomy {g h : H → ℝ} {gradH : H → H} {x : ℕ → H}
    {μg μh Lh θ : ℝ} {K : Set H}
    (hg : StrongConvexOn Set.univ μg g) (hh : StrongConvexOn Set.univ μh h)
    (hμ : 0 < μg + μh) (hLh : 0 < Lh)
    (hK : IsCompact K) (hxK : ∀ᶠ n in atTop, x n ∈ K)
    (hg_cont : Continuous g) (hh_cont : Continuous h)
    (hderiv : ∀ z, HasFDerivAt h (innerSL ℝ (gradH z)) z)
    (hLip : ∀ u v, ‖gradH u - gradH v‖ ≤ Lh * ‖u - v‖)
    (hdca : IsDCASequence g h Set.univ x (fun k ↦ gradH (x k)))
    (hθ : θ ∈ Set.Ico 0 1)
    (hpower : ∀ z, (0 : StrongDual ℝ H) ∈ limitingSubdiff (fun u ↦ ((g u - h u : ℝ) : EReal)) z →
      ∃ U ∈ 𝓝 z, ∃ η A, 0 < A ∧
        SatisfiesSubdiffKLOn (fun u ↦ ((g u - h u : ℝ) : EReal)) U (g z - h z) η
          (lojasiewiczProfile A θ)) :
    Summable (fun n ↦ dist (x n) (x (n + 1))) ∧
      ∃ z ∈ trajectoryLimitSet atTop (fun n ↦ x (n + 1)),
        Tendsto x atTop (𝓝 z) ∧
        (0 : StrongDual ℝ H) ∈ limitingSubdiff (fun u ↦ ((g u - h u : ℝ) : EReal)) z ∧
        (θ = 0 → ∃ N, ∀ n, x (N + n) = z) ∧
        (θ ∈ Set.Ioc 0 (1 / 2) → ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∃ M > (0 : ℝ), ∃ N,
          ∀ n, dist (x (N + n)) z ≤ M * q ^ n) ∧
        (θ ∈ Set.Ioo (1 / 2) 1 → ∃ M > (0 : ℝ), ∃ N,
          ∀ n, dist (x (N + n)) z ≤ M * ((n : ℝ) + 1) ^ (-((1 - θ) / (2 * θ - 1)))) := by
  let φ : H → EReal := fun u ↦ ((g u - h u : ℝ) : EReal)
  have hlocal : ∀ z, (0 : StrongDual ℝ H) ∈ limitingSubdiff φ z → HasLocalSubdiffKLAt φ z :=
    fun z hz ↦ by
      obtain ⟨U, hU, η, A, _, hkl⟩ := hpower z hz
      exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, U, hU, η, lojasiewiczProfile A θ,
        by simpa only [φ, EReal.toReal_coe] using hkl⟩
  obtain ⟨hsum, z, hz, hlim, hcrit, hcost⟩ :=
    dca_kl_convergence hg hh hμ hLh hK hxK hg_cont hh_cont hderiv hLip hdca hlocal
  let ξ : ℕ → StrongDual ℝ H := fun n ↦ innerSL ℝ (gradH (x n) - gradH (x (n + 1)))
  have hmem_res (n : ℕ) : ξ n ∈ limitingSubdiff φ (x (n + 1)) := by
    have hy_f : innerSL ℝ (gradH (x n)) ∈ frechetSubdiff (fun z ↦ (g z : EReal)) (x (n + 1)) := by
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ Eventually.of_forall fun z ↦ ?_⟩
      rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
      have hsub := (hdca n).2.2 z (Set.mem_univ z)
      simp only [innerSL_apply_apply]
      linarith [mul_nonneg hε.le (norm_nonneg (z - x (n + 1)))]
    have heq : φ = (fun z ↦ (g z : EReal) + ((-h z : ℝ) : EReal)) := by
      funext z; dsimp [φ]; rw [sub_eq_add_neg, ← EReal.coe_neg]
    have hreg : ξ n ∈ frechetSubdiff φ (x (n + 1)) := by
      rw [heq]
      refine (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
        (f := fun z ↦ (g z : EReal)) (g := fun z ↦ -h z) (hderiv (x (n + 1))).neg).mpr ?_
      simpa only [ξ, sub_neg_eq_add, map_sub, sub_add_cancel] using hy_f
    exact frechetSubdiff_subset_limitingSubdiff _ _ hreg
  have hnorm_res (n : ℕ) : ‖ξ n‖ ≤ Lh * dist (x n) (x (n + 1)) := by
    dsimp [ξ]; rw [innerSL_apply_norm, dist_eq_norm]; exact hLip (x n) (x (n + 1))
  have hdec (n : ℕ) :
      ((μg + μh) / 2) * dist (x n) (x (n + 1)) ^ 2 ≤
        (g (x n) - h (x n)) - (g (x (n + 1)) - h (x (n + 1))) := by
    rw [dist_comm, dist_eq_norm]
    exact dca_sufficient_decrease convex_univ hg hh hdca n
  have hanti : Antitone (fun n ↦ g (x n) - h (x n)) := antitone_nat_of_succ_le fun n ↦
    dca_monotone_descent hdca n
  let Eseq : ℕ → ℝ := fun n ↦ (g (x n) - h (x n)) - (g z - h z)
  have hE0 : ∀ n, 0 ≤ Eseq n := fun n ↦ sub_nonneg.mpr (le_of_tendsto hcost
    ((eventually_ge_atTop n).mono fun _ hk ↦ hanti hk))
  have hElim : Tendsto Eseq atTop (𝓝 0) := by
    simpa only [sub_self] using hcost.sub_const (g z - h z)
  obtain ⟨U, hU, η, A, hA, hKL⟩ := hpower z hcrit
  have htail : ∀ᶠ n in atTop, Eseq (n + 1) < η ∧
      (0 < Eseq (n + 1) → 1 ≤ deriv (lojasiewiczProfile A θ) (Eseq (n + 1)) * ‖ξ n‖) := by
    have hnear := (hlim.comp (tendsto_add_atTop_nat 1)).eventually hU
    have hval := (hcost.comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_lt_nhds (lt_add_of_pos_right (g z - h z) hKL.1.eta_pos))
    filter_upwards [hnear, hval] with n hn hv
    change x (n + 1) ∈ U at hn
    change g (x (n + 1)) - h (x (n + 1)) < (g z - h z) + η at hv
    refine ⟨by dsimp [Eseq]; linarith, fun hp ↦ ?_⟩
    have hb := hKL.2 (x (n + 1)) hn (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      ⟨by simpa only [φ, EReal.toReal_coe] using (show g z - h z < g (x (n + 1)) - h (x (n + 1)) by
          dsimp [Eseq] at hp; linarith),
        by simpa only [φ, EReal.toReal_coe] using hv⟩ (ξ n) (hmem_res n)
    simpa only [φ, EReal.toReal_coe] using hb
  let slope : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | k + 1 => ‖ξ k‖
  have hrates := kurdykaLojasiewicz_rate_trichotomy (x := x) (z := z) (E := Eseq) (slope := slope)
    (half_pos hμ) hLh hA hθ hE0 hElim
    (fun n ↦ by simpa only [Eseq, sub_sub_sub_cancel_right] using hdec n)
    (fun n ↦ by simpa only [slope] using hnorm_res n) hlim
    (htail.mono fun n hn ↦ ⟨hn.1, fun hp ↦ by simpa only [slope] using hn.2 hp⟩)
  exact ⟨hsum, z, hz, hlim, hcrit, hrates⟩

end InertialDCAAndKL

end OptimizationDynamics
