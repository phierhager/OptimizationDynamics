/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.GeneralizedNashQVI
public import OptimizationDynamics.VI.Perturbation
import OptimizationDynamics.ForMathlib.Analysis.Convex.KyFan
import OptimizationDynamics.ForMathlib.Topology.FixedPoint.FanGlicksberg
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.VI.WeakExistence
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Infinite-dimensional quasi-variational inequalities (`7.04`)

This module upgrades `Game.IsQVISolution` (from `GeneralizedNashQVI.lean`, reused without
duplication) from finite-dimensional compactness to arbitrary locally convex Hausdorff topological
vector spaces, reflexive real Banach spaces, complete real Hilbert spaces, and ordered spaces:

1. **Locally convex TVS existence (`qvi_exists_compact_tvs`, `[chan1982]`)**: Generalizes
   Chan–Pang / Harker QVI existence from `[FiniteDimensional ℝ E]` to arbitrary locally convex
   Hausdorff real TVS via `fan_glicksberg_fixedPoint` (no completeness, metrizability, or
   monotonicity required).
2. **Reflexive Banach-space Mosco–QVI existence (`qvi_exists_mosco_reflexive`, `[mosco1976]`)**:
   Uses Minty's characterization together with `fan_glicksberg_fixedPoint` in the weak topology so
   that `F` need only be **monotone and norm-continuous** (NOT compact and NOT weak-to-norm
   continuous — e.g. `F = id` on `ℓ²`!).
3. **General projection-Lipschitz Hilbert QVI (`qvi_exists_unique_projection_lipschitz_hilbert`,
   `[harker1991]`)**: Generalizes pure-translation moving-set QVIs (`m x + C`) to arbitrary moving
   nonempty closed convex sets `K : H → Set H` satisfying `‖P_{K x} z - P_{K y} z‖ ≤ κ ‖x - y‖`.
4. **Sequential Mosco closedness (`qvi_solution_weak_limit_of_mosco`, `[mosco1969]`)**: Reuses
   `IsMoscoConvergent` to prove that weak limits of QVI solutions solve the limit QVI.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.VI

section LocallyConvexTVS

/-- **Chan–Pang / Harker QVI existence on arbitrary locally convex Hausdorff TVS (`7.04`).**
Let `E` be any locally convex Hausdorff real topological vector space (no finite dimension,
completeness, or metrizability), `s ⊆ E` a nonempty compact convex set, `F : E → StrongDual ℝ E`
with jointly continuous evaluation on `s × (s - s)` (for example, norm-continuous `F` on a normed
space), and `K : E → Set E` a correspondence with nonempty convex values in `s`, closed graph on
`s × E`, and topological lower hemicontinuity on `s`. Then `QVI(F, K)` admits a solution in `s`.

Adapted from [chan1982]; differs from the finite-dimensional statement by working in an arbitrary
locally convex Hausdorff real TVS via `fan_glicksberg_fixedPoint`. -/
@[main_result, cite chan1982 "Theorem 3.1, quasi-variational inequality existence"
  (relation := adapted)]
theorem qvi_exists_compact_tvs {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E]
    {s : Set E} (hconv : Convex ℝ s) (hcomp : IsCompact s) (hne : s.Nonempty)
    {F : E → E →L[ℝ] ℝ}
    (hFpair : ContinuousOn (fun p : E × E ↦ F p.1 p.2) (s ×ˢ univ))
    {K : E → Set E}
    (hmaps : ∀ x ∈ s, K x ⊆ s)
    (hKconv : ∀ x ∈ s, Convex ℝ (K x))
    (hKne : ∀ x ∈ s, (K x).Nonempty)
    (hKclosed : IsClosed {z : s × E | z.2 ∈ K z.1})
    (hKlhc : LowerHemicontinuous K) :
    ∃ x ∈ s, x ∈ K x ∧ ∀ y ∈ K x, 0 ≤ F x (y - x) := by
  let S : E → Set E := fun x ↦ {y ∈ K x | ∀ z ∈ K x, 0 ≤ F x (z - y)}
  have hSmaps : ∀ x ∈ s, S x ⊆ s := fun x hx _ hy ↦ hmaps x hx hy.1
  have hSconv : ∀ x ∈ s, Convex ℝ (S x) := by
    intro x hx y₁ hy₁ y₂ hy₂ a b ha hb hab
    refine ⟨hKconv x hx hy₁.1 hy₂.1 ha hb hab, fun z hz ↦ ?_⟩
    have hsub : z - (a • y₁ + b • y₂) = a • (z - y₁) + b • (z - y₂) := by
      calc z - (a • y₁ + b • y₂)
          = (a + b) • z - (a • y₁ + b • y₂) := by rw [hab, one_smul]
        _ = (a • z - a • y₁) + (b • z - b • y₂) := by rw [add_smul]; abel
        _ = a • (z - y₁) + b • (z - y₂) := by rw [smul_sub, smul_sub]
    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [hy₁.2 z hz, hy₂.2 z hz]
  have hSne : ∀ x ∈ s, (S x).Nonempty := by
    intro x hx
    have hKx_closed : IsClosed (K x) :=
      hKclosed.preimage ((continuous_const (y := (⟨x, hx⟩ : s))).prodMk continuous_id)
    have hKx_comp : IsCompact (K x) := hcomp.of_isClosed_subset hKx_closed (hmaps x hx)
    -- Apply Ky Fan's inequality to φ(y, z) = F x (y - z) (continuous & affine in z).
    have hkf : ∃ y ∈ K x, ∀ z ∈ K x, F x (y - z) ≤ 0 :=
      Minimax.kyFan_inequality (hKne x hx) hKx_comp (hKconv x hx)
        (fun z _ ↦ ((F x).continuous.comp (continuous_id.sub continuous_const))
          |>.lowerSemicontinuous.lowerSemicontinuousOn (K x))
        (fun y _ ↦ by
          refine ConcaveOn.quasiconcaveOn ⟨hKconv x hx, fun a _ b _ c d hc hd hcd ↦ ?_⟩
          have hsub : y - (c • a + d • b) = c • (y - a) + d • (y - b) := by
            calc y - (c • a + d • b)
                = (c + d) • y - (c • a + d • b) := by rw [hcd, one_smul]
              _ = c • (y - a) + d • (y - b) := by rw [add_smul, smul_sub, smul_sub]; abel
          simp only [smul_eq_mul, hsub, map_add, map_smul]
          exact le_rfl)
        (fun y _ ↦ by simp)
    obtain ⟨y, hyK, hyle⟩ := hkf
    refine ⟨y, hyK, fun z hz ↦ ?_⟩
    have := hyle z hz
    rw [show z - y = -(y - z) by abel, map_neg]
    linarith
  have hSgraph : IsClosed {p : s × E | p.2 ∈ S p.1} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨⟨x, hx⟩, y⟩ hnot
    by_cases hyK : y ∈ K x
    · have hfail : ¬ ∀ z ∈ K x, 0 ≤ F x (z - y) := fun hall ↦ hnot ⟨hyK, hall⟩
      push Not at hfail
      obtain ⟨z, hzK, hlt⟩ := hfail
      have hcont : Continuous (fun q : (s × E) × E ↦ F q.1.1.1 (q.2 - q.1.2)) :=
        hFpair.comp_continuous
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_snd.sub (continuous_snd.comp continuous_fst)))
          (fun q ↦ ⟨q.1.1.2, mem_univ _⟩)
      have hopen : IsOpen {q : (s × E) × E | F q.1.1.1 (q.2 - q.1.2) < 0} :=
        isOpen_lt hcont continuous_const
      obtain ⟨U, W, hUopen, hWopen, hUmem, hWmem, hUW⟩ :=
        isOpen_prod_iff.mp hopen (⟨x, hx⟩, y) z hlt
      have hU_lhc : ∀ᶠ u in 𝓝 x, (K u ∩ W).Nonempty :=
        (hKlhc x W ⟨hWopen, z, hzK, hWmem⟩).mono fun _ h ↦ h.2
      have hfst_cont : Continuous (fun q : s × E ↦ q.1.1) :=
        continuous_subtype_val.comp continuous_fst
      have hN_lhc : ∀ᶠ q : s × E in 𝓝 (⟨x, hx⟩, y), (K q.1.1 ∩ W).Nonempty :=
        (hfst_cont.tendsto (⟨x, hx⟩, y)).eventually hU_lhc
      filter_upwards [hUopen.mem_nhds hUmem, hN_lhc] with q hqU hqlhc hqS
      obtain ⟨w, hwK, hwW⟩ := hqlhc
      have hwlt : F q.1.1 (w - q.2) < 0 := hUW (show (q, w) ∈ U ×ˢ W from ⟨hqU, hwW⟩)
      linarith [hqS.2 w hwK]
    · filter_upwards [hKclosed.isOpen_compl.mem_nhds hyK] with q hq hqS
      exact hq hqS.1
  obtain ⟨x, hx, hxS⟩ := fan_glicksberg_fixedPoint hconv hcomp hne hSgraph hSmaps hSconv hSne
  exact ⟨x, hx, hxS.1, hxS.2⟩

end LocallyConvexTVS

section ReflexiveMoscoQVI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsReflexive ℝ E]

/-- **Mosco–QVI existence on arbitrary reflexive real Banach spaces (`7.04`).**
Let `E` be an arbitrary reflexive real normed space (no finite dimension or separability), `s ⊆ E`
a nonempty bounded closed convex set, `F : E → StrongDual ℝ E` a monotone norm-continuous operator
(neither compactness nor weak-to-norm continuity is needed — e.g. `F = id` on `ℓ²`!), and
`K : E → Set E` a correspondence with nonempty convex values in `s`, weak-weak closed graph on
`s × E`, and weak-to-norm lower hemicontinuity (for every net `u ⇀ x` in `s`, every `z ∈ K x`, and
every `ε > 0`, eventually `K u` meets the norm ball `B(z, ε)`). Then `QVI(F, K)` admits a solution
in `s`.

Adapted from [mosco1976]; differs from the paper's variational-inequality formulation by applying
Minty's characterization together with `fan_glicksberg_fixedPoint` on `WeakSpace ℝ E`. -/
@[main_result, cite mosco1976 "Theorem 2.1, implicit variational inequalities"
  (relation := adapted)]
theorem qvi_exists_mosco_reflexive {s : Set E}
    (hconv : Convex ℝ s) (hclosed : IsClosed s) (hbdd : Bornology.IsBounded s) (hne : s.Nonempty)
    {F : E → StrongDual ℝ E}
    (hmono : IsMonotoneOn F s) (hFcont : ContinuousOn F s)
    {K : E → Set E}
    (hmaps : ∀ x ∈ s, K x ⊆ s)
    (hKconv : ∀ x ∈ s, Convex ℝ (K x))
    (hKcl : ∀ x ∈ s, IsClosed (K x))
    (hKne : ∀ x ∈ s, (K x).Nonempty)
    (hKgraph : IsClosed {p : (toWeakSpace ℝ E '' s) × WeakSpace ℝ E |
      (toWeakSpace ℝ E).symm p.2 ∈ K ((toWeakSpace ℝ E).symm p.1.1)})
    (hKlhc : ∀ x ∈ s, ∀ z ∈ K x, ∀ ε > 0,
      ∀ᶠ u in 𝓝 (toWeakSpace ℝ E x),
        (toWeakSpace ℝ E).symm u ∈ s → ∃ w ∈ K ((toWeakSpace ℝ E).symm u), ‖w - z‖ < ε) :
    ∃ x ∈ s, Game.IsQVISolution F K x := by
  let e := toWeakSpace ℝ E
  let sW : Set (WeakSpace ℝ E) := e '' s
  have hsW_conv : Convex ℝ sW := hconv.linear_image e.toLinearMap
  have hsW_comp : IsCompact sW :=
    NormedSpace.IsReflexive.isCompact_toWeakSpace_image hbdd hclosed hconv
  have hsW_ne : sW.Nonempty := hne.image e
  let SW : WeakSpace ℝ E → Set (WeakSpace ℝ E) := fun xW ↦
    let x := e.symm xW
    {yW | e.symm yW ∈ K x ∧ IsVISolution F (K x) (e.symm yW)}
  have hmem_s : ∀ xW ∈ sW, e.symm xW ∈ s := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [e] using hx
  have hSW_maps : ∀ xW ∈ sW, SW xW ⊆ sW := fun xW hxW yW hyW ↦
    ⟨e.symm yW, hmaps _ (hmem_s xW hxW) hyW.1, by simp [e]⟩
  have hSW_conv : ∀ xW ∈ sW, Convex ℝ (SW xW) := by
    intro xW hxW y₁ hy₁ y₂ hy₂ a b ha hb hab
    have hx := hmem_s xW hxW
    have hKsub := hmaps _ hx
    have hFhh : IsHemicontinuousOn F (K (e.symm xW)) :=
      (hFcont.mono hKsub).isHemicontinuousOn (hKconv _ hx)
    have hm1 := hy₁.2.isMintySolution (hmono.mono hKsub)
    have hm2 := hy₂.2.isMintySolution (hmono.mono hKsub)
    have hcomb_mem : e.symm (a • y₁ + b • y₂) ∈ K (e.symm xW) := by
      have : e.symm (a • y₁ + b • y₂) = a • e.symm y₁ + b • e.symm y₂ := by
        simp [map_add, map_smul]
      rw [this]
      exact hKconv _ hx hy₁.1 hy₂.1 ha hb hab
    have hminty : IsMintySolution F (K (e.symm xW)) (e.symm (a • y₁ + b • y₂)) := by
      refine ⟨hcomb_mem, fun z hz ↦ ?_⟩
      have hsub : z - e.symm (a • y₁ + b • y₂) =
          a • (z - e.symm y₁) + b • (z - e.symm y₂) := by
        have hlin : e.symm (a • y₁ + b • y₂) = a • e.symm y₁ + b • e.symm y₂ := by
          simp [map_add, map_smul]
        rw [hlin]
        calc z - (a • e.symm y₁ + b • e.symm y₂)
            = (a + b) • z - (a • e.symm y₁ + b • e.symm y₂) := by rw [hab, one_smul]
          _ = a • (z - e.symm y₁) + b • (z - e.symm y₂) := by
            rw [add_smul, smul_sub, smul_sub]; abel
      rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      nlinarith [hm1.2 hz, hm2.2 hz]
    exact ⟨hcomb_mem, hminty.isVISolution (hKconv _ hx) hFhh⟩
  have hSW_ne : ∀ xW ∈ sW, (SW xW).Nonempty := by
    intro xW hxW
    have hx := hmem_s xW hxW
    have hKsub := hmaps _ hx
    obtain ⟨y, hy⟩ := exists_isVISolution_of_reflexive (hKconv _ hx) (hKne _ hx) (hKcl _ hx)
      (hbdd.subset hKsub) (hmono.mono hKsub)
      ((hFcont.mono hKsub).isHemicontinuousOn (hKconv _ hx))
    exact ⟨e y, by simpa [e] using hy.1, by simpa [e] using hy⟩
  -- Closed graph in sW × WeakSpace ℝ E via Minty's lemma + weak-to-norm lower hemicontinuity!
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  have hR_nonneg : 0 ≤ R := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact (norm_nonneg x₀).trans (by simpa using hR hx₀)
  have hSW_graph : IsClosed {p : sW × WeakSpace ℝ E | p.2 ∈ SW p.1} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨⟨xW, hxW⟩, yW⟩ hnot
    have hx := hmem_s xW hxW
    have hKsub := hmaps _ hx
    by_cases hyK : e.symm yW ∈ K (e.symm xW)
    · -- Since yW ∉ SW xW and y ∈ K x, Minty fails at some z ∈ K x: ⟨F z, z - y⟩ < 0.
      have hnot_minty : ¬ IsMintySolution F (K (e.symm xW)) (e.symm yW) := by
        intro hm
        exact hnot ⟨hyK, hm.isVISolution (hKconv _ hx)
          ((hFcont.mono hKsub).isHemicontinuousOn (hKconv _ hx))⟩
      rw [IsMintySolution] at hnot_minty
      push Not at hnot_minty
      obtain ⟨z, hzK, hlt⟩ := hnot_minty hyK
      let γ : ℝ := -F z (z - e.symm yW)
      have hγ : 0 < γ := neg_pos.mpr hlt
      have hz_s : z ∈ s := hKsub hzK
      -- By norm continuity of F at z, pick δ > 0 so ‖F w - F z‖ < γ / (4 * (2R + 1)) on B(z, δ).
      let η : ℝ := γ / (4 * (2 * R + 1))
      have hη : 0 < η := by positivity
      have hFc := (hFcont.continuousWithinAt hz_s).eventually
        (Metric.ball_mem_nhds (F z) hη)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hFc
      obtain ⟨δ₁, hδ₁, hFball⟩ := hFc
      let δ₂ : ℝ := γ / (4 * (‖F z‖ + 1))
      have hδ₂ : 0 < δ₂ := by positivity
      let δ : ℝ := min δ₁ δ₂
      have hδ : 0 < δ := lt_min hδ₁ hδ₂
      -- Weak-to-norm LHC gives neighborhood U₁ of xW where K u hits B(z, δ).
      have hU₁ := hKlhc (e.symm xW) hx z hzK δ hδ
      have hx_eq : e (e.symm xW) = xW := e.apply_symm_apply xW
      rw [hx_eq] at hU₁
      -- Weak neighborhood U₂ of yW where |F z (e.symm vW - e.symm yW)| < γ / 4.
      have hpair_cont : Continuous (fun vW : WeakSpace ℝ E ↦ F z (e.symm vW)) :=
        WeakBilin.eval_continuous (topDualPairing ℝ E).flip (F z)
      have hU₂ : ∀ᶠ vW in 𝓝 yW, |F z (e.symm vW - e.symm yW)| < γ / 4 := by
        have h := hpair_cont.continuousAt.eventually
          (Metric.ball_mem_nhds (F z (e.symm yW)) (show 0 < γ / 4 by linarith))
        refine h.mono fun vW hvW ↦ ?_
        simpa [Real.dist_eq, map_sub] using hvW
      -- Combine into a neighborhood of (⟨xW, hxW⟩, yW) in sW × WeakSpace ℝ E.
      have hfst_cont : Continuous (fun q : sW × WeakSpace ℝ E ↦ q.1.1) :=
        continuous_subtype_val.comp continuous_fst
      have hN1 : ∀ᶠ q : sW × WeakSpace ℝ E in 𝓝 (⟨xW, hxW⟩, yW),
          e.symm q.1.1 ∈ s → ∃ w ∈ K (e.symm q.1.1), ‖w - z‖ < δ :=
        (hfst_cont.tendsto (⟨xW, hxW⟩, yW)).eventually hU₁
      have hN2 : ∀ᶠ q : sW × WeakSpace ℝ E in 𝓝 (⟨xW, hxW⟩, yW),
          |F z (e.symm q.2 - e.symm yW)| < γ / 4 :=
        ((continuous_snd : Continuous (Prod.snd : sW × WeakSpace ℝ E → WeakSpace ℝ E)).tendsto
          (⟨xW, hxW⟩, yW)).eventually hU₂
      filter_upwards [hN1, hN2] with q hq1 hq2 hq_mem
      have hu_s : e.symm q.1.1 ∈ s := hmem_s q.1.1 q.1.2
      obtain ⟨w, hwK, hwδ⟩ := hq1 hu_s
      have hw_s : w ∈ s := hmaps _ hu_s hwK
      have hwy_norm : ‖w - e.symm q.2‖ ≤ 2 * R := by
        have hwR : ‖w‖ ≤ R := by simpa using hR hw_s
        have hqR : ‖e.symm q.2‖ ≤ R := by simpa using hR (hmaps _ hu_s hq_mem.1)
        calc ‖w - e.symm q.2‖ ≤ ‖w‖ + ‖e.symm q.2‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add hwR hqR
          _ = 2 * R := by ring
      have hFw : ‖F w - F z‖ < η := by
        have := hFball (show dist w z < δ₁ by
          rw [dist_eq_norm]; exact lt_of_lt_of_le hwδ (min_le_left _ _)) hw_s
        simpa [dist_eq_norm] using this
      have h1 : |F w (w - e.symm q.2) - F z (w - e.symm q.2)| < γ / 4 := by
        have hle : |(F w - F z) (w - e.symm q.2)| ≤ ‖F w - F z‖ * ‖w - e.symm q.2‖ :=
          (F w - F z).le_opNorm _
        have hlt1 : ‖F w - F z‖ * ‖w - e.symm q.2‖ < η * (2 * R + 1) := by
          calc ‖F w - F z‖ * ‖w - e.symm q.2‖
              ≤ ‖F w - F z‖ * (2 * R + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
            _ < η * (2 * R + 1) := mul_lt_mul_of_pos_right hFw (by linarith)
        have heq : η * (2 * R + 1) = γ / 4 := by dsimp [η]; field_simp
        rw [sub_apply] at hle
        linarith
      have h2 : |F z (w - z)| < γ / 4 := by
        have hle : |F z (w - z)| ≤ ‖F z‖ * ‖w - z‖ := (F z).le_opNorm _
        have hlt2 : ‖F z‖ * ‖w - z‖ < (‖F z‖ + 1) * δ₂ := by
          calc ‖F z‖ * ‖w - z‖
              ≤ (‖F z‖ + 1) * ‖w - z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            _ < (‖F z‖ + 1) * δ₂ :=
                mul_lt_mul_of_pos_left (lt_of_lt_of_le hwδ (min_le_right _ _)) (by positivity)
        have heq : (‖F z‖ + 1) * δ₂ = γ / 4 := by dsimp [δ₂]; field_simp
        linarith
      have h3 : |F z (e.symm q.2 - e.symm yW)| < γ / 4 := hq2
      have hdecomp : F w (w - e.symm q.2) - F z (z - e.symm yW) =
          (F w (w - e.symm q.2) - F z (w - e.symm q.2)) +
          F z (w - z) - F z (e.symm q.2 - e.symm yW) := by
        simp only [map_sub]; ring
      have hge := (hq_mem.2.isMintySolution (hmono.mono (hmaps _ hu_s))).2 hwK
      have h1' := (abs_lt.mp h1).2
      have h2' := (abs_lt.mp h2).2
      have h3' := (abs_lt.mp h3).1
      linarith [hdecomp, hge]
    · -- Already outside the closed graph of K!
      have hopen : IsOpen ({p : sW × WeakSpace ℝ E |
          e.symm p.2 ∈ K (e.symm p.1.1)}ᶜ) := hKgraph.isOpen_compl
      filter_upwards [hopen.mem_nhds hyK] with q hq hmem
      exact hq hmem.1
  have : LocallyConvexSpace ℝ (WeakSpace ℝ E) :=
    ((topDualPairing ℝ E).flip.weakBilin_withSeminorms).toLocallyConvexSpace
  have : T2Space (WeakSpace ℝ E) :=
    (WeakBilin.isEmbedding (B := (topDualPairing ℝ E).flip) fun a b h ↦ by
      by_contra hne
      obtain ⟨f, _, hf⟩ := exists_dual_vector ℝ (a - b) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
      have h0 : f (a - b) = 0 := by
        have := DFunLike.congr_fun h f
        change f a = f b at this
        rw [map_sub, this, sub_self]
      rw [h0] at hf
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne) (by exact_mod_cast hf.symm)).t2Space
  obtain ⟨xW, hxW, hxSW⟩ :=
    fan_glicksberg_fixedPoint hsW_conv hsW_comp hsW_ne hSW_graph hSW_maps hSW_conv hSW_ne
  exact ⟨e.symm xW, hmem_s xW hxW, hxSW.1, hxSW.2.2⟩

/-- **General projection-Lipschitz Hilbert-space QVI existence and uniqueness (`7.04`).**
On any complete real Hilbert space `H` (no finite dimension or compactness!), if `K : H → Set H`
takes nonempty closed convex values with projection-Lipschitz sensitivity
`‖metricProjection (K x) z - metricProjection (K y) z‖ ≤ κ * ‖x - y‖` for all `x, y, z : H`,
`F : H → H` is `μ`-strongly monotone and `L`-Lipschitz, and `κ + √(1 - 2αμ + α²L²) < 1` for some
`α > 0`, then `QVI(F, K)` admits a unique solution in `H`.

Adapted from [harker1991]; differs from the translation-only moving-set result by handling
arbitrary projection-Lipschitz moving convex sets `K x` (including scaling/implicit obstacles). -/
@[main_result, cite harker1991 "Section 2, strongly monotone QVI contraction" (relation := adapted)]
theorem qvi_exists_unique_projection_lipschitz_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : H → Set H)
    (hKne : ∀ x, (K x).Nonempty) (hKcl : ∀ x, IsClosed (K x)) (hKconv : ∀ x, Convex ℝ (K x))
    {F : H → H} {μ L κ α : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ)
    (hmono : ∀ x y, μ * ‖x - y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ)
    (hFlip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hPlip : ∀ x y z, ‖metricProjection (K x) z - metricProjection (K y) z‖ ≤ κ * ‖x - y‖)
    (hL2 : 0 ≤ 1 - 2 * α * μ + α ^ 2 * L ^ 2)
    (hcontr : κ + Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2) < 1) :
    ∃! x : H, Game.IsQVISolution (fun u ↦ innerSL ℝ (F u)) K x := by
  have hP : ∀ x, IsMetricProjection (K x) (metricProjection (K x)) :=
    fun x ↦ isMetricProjection_metricProjection (hKne x) (hKcl x).isComplete (hKconv x)
  let T : H → H := fun x ↦ metricProjection (K x) (x - α • F x)
  have hPne : ∀ x u v, ‖metricProjection (K x) u - metricProjection (K x) v‖ ≤ ‖u - v‖ := by
    intro x u v
    have h1 := (hP x).firmlyNonexpansive u v
    have h2 := real_inner_le_norm (metricProjection (K x) u - metricProjection (K x) v) (u - v)
    by_cases h0 : ‖metricProjection (K x) u - metricProjection (K x) v‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hp : 0 < ‖metricProjection (K x) u - metricProjection (K x) v‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hstep : ∀ x y, ‖(x - α • F x) - (y - α • F y)‖ ≤
      Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2) * ‖x - y‖ := by
    intro x y
    have hsq : ‖(x - α • F x) - (y - α • F y)‖ ^ 2 ≤
        (1 - 2 * α * μ + α ^ 2 * L ^ 2) * ‖x - y‖ ^ 2 := by
      have hre : (x - α • F x) - (y - α • F y) = (x - y) - α • (F x - F y) := by
        rw [smul_sub]; abel
      rw [hre, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα.le,
        mul_pow]
      have hf2 : ‖F x - F y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
        nlinarith [hFlip x y, norm_nonneg (F x - F y), norm_nonneg (x - y)]
      have hm1 : μ * ‖x - y‖ ^ 2 ≤ ⟪x - y, F x - F y⟫_ℝ := by
        rw [real_inner_comm]; exact hmono x y
      nlinarith [sq_nonneg α]
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hL2, Real.sqrt_sq (norm_nonneg _)] at hs
  let q : NNReal := ⟨κ + Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2), by positivity⟩
  have hq : q < 1 := by exact_mod_cast hcontr
  have hc : ContractingWith q T :=
    ⟨hq, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖T x - T y‖
          ≤ ‖metricProjection (K x) (x - α • F x) - metricProjection (K x) (y - α • F y)‖ +
            ‖metricProjection (K x) (y - α • F y) - metricProjection (K y) (y - α • F y)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ‖(x - α • F x) - (y - α • F y)‖ + κ * ‖x - y‖ :=
            add_le_add (hPne x _ _) (hPlip x y _)
        _ ≤ Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2) * ‖x - y‖ + κ * ‖x - y‖ :=
            add_le_add (hstep x y) le_rfl
        _ = (q : ℝ) * ‖x - y‖ := by
          change _ = (κ + Real.sqrt (1 - 2 * α * μ + α ^ 2 * L ^ 2)) * ‖x - y‖; ring⟩
  have hiff : ∀ x, Game.IsQVISolution (fun u ↦ innerSL ℝ (F u)) K x ↔ T x = x := by
    intro x
    constructor
    · rintro ⟨hxK, hvi⟩
      refine (hP x).eq_of_inner_le_zero (a := x - α • F x) hxK fun u hu ↦ ?_
      have hv := hvi u hu
      simp only [innerSL_apply_apply] at hv
      have he1 : x - α • F x - x = -(α • F x) := by abel
      rw [he1, inner_neg_left, real_inner_smul_left]
      nlinarith
    · intro hfix
      have hfix' : metricProjection (K x) (x - α • F x) = x := hfix
      have hxK : x ∈ K x := by
        have := ((hP x) (x - α • F x)).1
        rwa [hfix'] at this
      refine ⟨hxK, fun u hu ↦ ?_⟩
      have hpr := ((hP x) (x - α • F x)).2 hu
      rw [hfix'] at hpr
      have he1 : x - α • F x - x = -(α • F x) := by abel
      rw [he1, inner_neg_left, real_inner_smul_left] at hpr
      simp only [innerSL_apply_apply]
      nlinarith
  exact ⟨hc.fixedPoint T, (hiff _).mpr hc.fixedPoint_isFixedPt,
    fun y hy ↦ hc.fixedPoint_unique ((hiff y).mp hy)⟩

omit [NormedSpace.IsReflexive ℝ E] in
/-- **Sequential Mosco weak-limit stability of QVI solutions (`7.04`).**
If a sequence `x n` solves `QVI(F, K n)` and converges weakly to `x₀` in a real normed space `E`,
while the sets `K n` Mosco-converge to `K₀` (`IsMoscoConvergent`, reused from `Perturbation.lean`),
and `F` is monotone and norm-continuous, then `x₀` solves `QVI(F, K₀)`.

Adapted from [mosco1969]; differs from the fixed-set stability lemma by allowing state-dependent
QVI feasible sets `K n`. -/
@[main_result, cite mosco1969 "Theorem 1.1, Mosco stability" (relation := adapted)]
theorem qvi_solution_weak_limit_of_mosco {F : E → StrongDual ℝ E}
    {K : ℕ → E → Set E} {K₀ : E → Set E} {x : ℕ → E} {x₀ : E}
    (hK₀conv : Convex ℝ (K₀ x₀))
    (hFmono : ∀ n, IsMonotoneOn F (K n (x n)))
    (hFcont : ∀ y ∈ K₀ x₀, ContinuousAt F y)
    (hM : IsMoscoConvergent (fun n ↦ K n (x n)) (K₀ x₀))
    (hsol : ∀ n, Game.IsQVISolution F (K n) (x n))
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E x₀))) :
    Game.IsQVISolution F K₀ x₀ := by
  have hx₀_mem : x₀ ∈ K₀ x₀ :=
    hM.mem_of_weak_limit strictMono_id (fun n ↦ (hsol n).1) hlim
  have hFhh : IsHemicontinuousOn F (K₀ x₀) :=
    ContinuousOn.isHemicontinuousOn hK₀conv (fun y hy ↦ (hFcont y hy).continuousWithinAt)
  obtain ⟨Cx, hCx⟩ := (isBounded_range_of_tendsto_toWeakSpace hlim).subset_closedBall 0
  have hCx' : ∀ n, ‖x n‖ ≤ Cx := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hCx (mem_range_self n)
  have hminty : IsMintySolution F (K₀ x₀) x₀ := by
    refine ⟨hx₀_mem, fun y hy ↦ ?_⟩
    obtain ⟨z, hzK, hzlim⟩ := hM.exists_strong_approx hy
    obtain ⟨Cz, hCz⟩ := (Metric.isBounded_range_of_tendsto _ hzlim).subset_closedBall 0
    have hCz' : ∀ n, ‖z n‖ ≤ Cz := fun n ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hCz (mem_range_self n)
    have hpair : Tendsto (fun n ↦ F (z n) (z n - x n)) atTop (𝓝 (F y (y - x₀))) := by
      have hsub : Tendsto (fun n ↦ toWeakSpace ℝ E (z n - x n)) atTop
          (𝓝 (toWeakSpace ℝ E (y - x₀))) := by
        simpa only [map_sub] using hzlim.toWeakSpace.sub hlim
      have h1 : Tendsto (fun n ↦ F y (z n - x n)) atTop (𝓝 (F y (y - x₀))) :=
        (WeakBilin.eval_continuous (topDualPairing ℝ E).flip (F y)).tendsto _ |>.comp hsub
      have hdiff_zero : Tendsto (fun n ↦ (F (z n) - F y) (z n - x n)) atTop (𝓝 0) := by
        have hFlim : Tendsto (fun n ↦ ‖F (z n) - F y‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp ((hFcont y hy).tendsto.comp hzlim)
        have hbound : Tendsto (fun n ↦ ‖F (z n) - F y‖ * (max Cz 0 + max Cx 0)) atTop (𝓝 0) := by
          simpa using hFlim.mul_const (max Cz 0 + max Cx 0)
        refine squeeze_zero_norm (fun n ↦ ?_) hbound
        have hnorm : ‖z n - x n‖ ≤ max Cz 0 + max Cx 0 :=
          (norm_sub_le _ _).trans (add_le_add ((hCz' n).trans (le_max_left _ _))
            ((hCx' n).trans (le_max_left _ _)))
        exact ((F (z n) - F y).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
      have heq : (fun n ↦ F (z n) (z n - x n)) =
          fun n ↦ (F (z n) - F y) (z n - x n) + F y (z n - x n) := by
        funext n; simp
      rw [heq]
      simpa using hdiff_zero.add h1
    have hnn : ∀ᶠ n in atTop, 0 ≤ F (z n) (z n - x n) :=
      hzK.mono fun n hzn ↦
        ((show IsVISolution F (K n (x n)) (x n) from ⟨(hsol n).1, (hsol n).2⟩).isMintySolution
          (hFmono n)).2 hzn
    exact ge_of_tendsto hpair hnn
  exact hminty.isVISolution hK₀conv hFhh

end ReflexiveMoscoQVI

end OptimizationDynamics.VI
