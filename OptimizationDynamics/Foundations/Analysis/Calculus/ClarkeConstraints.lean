/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from PaperLib/Optimization/VariationalAnalysis/BanachClarke.lean in formal-papers,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026i]).
Changes: selected Slater intersection proof on shared guarded Clarke objects,
mathlib weak-dual evaluation separation and direct bipolar inequalities without
alternate closure/polar objects; local complementary KKT extension; Lean/mathlib v4.34.1.
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeGeometry
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeCalculus
import OptimizationDynamics.Foundations.Analysis.LocallyConvex.WeakDualSeparation
import Mathlib.Analysis.LocallyConvex.Separation
import OptimizationDynamics.Meta.Provenance

/-!
# Clarke Slater intersection and constructed complementary stationarity

A strict Clarke tangent descent direction controls the multiplier cone in the weak dual,
yielding the normal-intersection inclusion on arbitrary real seminormed spaces. Combining
it with exact distance penalization constructs KKT witnesses and complementarity.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise

namespace OptimizationDynamics.VariationalAnalysis

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma isLocallyLipschitzWithAt_infDist {E : Type*} [SeminormedAddCommGroup E]
    (S : Set E) (x : E) : IsLocallyLipschitzWithAt 1 (fun z : E ↦ Metric.infDist z S) x :=
  (isLocallyLipschitzWithAt_iff).2 ⟨zero_le_one, Set.univ, univ_mem, fun y _ z _ ↦ by
    simpa [one_mul, dist_eq_norm, Real.dist_eq] using
      (Metric.lipschitz_infDist_pt S).dist_le_mul y z⟩

private theorem mem_of_forall_dual_nonpos {K : Set E} (h0 : (0 : E) ∈ K)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_cone : ∀ c : ℝ, 0 ≤ c → ∀ w ∈ K, c • w ∈ K) {v : E}
    (hv : ∀ ξ : StrongDual ℝ E, (∀ w ∈ K, ξ w ≤ 0) → ξ v ≤ 0) : v ∈ K := by
  by_contra hv_notMem
  obtain ⟨ξ, u, hK_lt, hv_gt⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hv_notMem
  have hu_pos : 0 < u := by simpa using hK_lt 0 h0
  have hξ_polar : ∀ w ∈ K, ξ w ≤ 0 := fun w hw ↦ by
    by_contra hpos; push Not at hpos
    have hlt := hK_lt ((u / ξ w) • w) (hK_cone (u / ξ w) (div_nonneg hu_pos.le hpos.le) w hw)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hlt; exact lt_irrefl u hlt
  linarith [hv ξ hξ_polar]

private lemma isCompact_toWeakDual_clarkeSubdiff {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) :
    IsCompact (StrongDual.toWeakDual '' clarkeSubdiff f x) := by
  have heq : StrongDual.toWeakDual '' clarkeSubdiff f x =
      (WeakDual.toStrongDual ⁻¹' clarkeSubdiff f x : Set (WeakDual ℝ E)) := by
    ext η
    exact ⟨fun ⟨_, hξ, h⟩ ↦ h ▸ hξ, fun h ↦ ⟨WeakDual.toStrongDual η, h, rfl⟩⟩
  rw [heq]
  exact hf.isCompact_weakDual_clarkeSubdiff

private lemma distClarkeTangentCone_inter_subset_of_lt {Ω : Set E} {G : E → ℝ} {x : E}
    (hx : x ∈ Ω) (hxG : G x = 0) (hG : IsLocallyLipschitzAt G x) {w : E}
    (hwΩ : w ∈ distClarkeTangentCone Ω x) (hwG : clarkeDirDeriv G x w < 0) :
    w ∈ distClarkeTangentCone (Ω ∩ {y : E | G y ≤ 0}) x := by
  set S : Set E := Ω ∩ {y : E | G y ≤ 0}
  have hxS : x ∈ S := ⟨hx, hxG.le⟩
  rw [mem_distClarkeTangentCone_iff_le_zero (subset_closure hxS)]
  obtain ⟨KG, hKG⟩ := hG; rcases (isLocallyLipschitzWithAt_iff).1 hKG with ⟨hKG_nn, U, hU, hGlip⟩
  have hr : (clarkeDirDeriv G x w).toReal < 0 := by
    rwa [← hKG.coe_toReal_clarkeDirDeriv w, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hwG
  set c : ℝ := -(clarkeDirDeriv G x w).toReal / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hwG_lt : clarkeDirDeriv G x w < ((-c : ℝ) : EReal) := by
    rw [← hKG.coe_toReal_clarkeDirDeriv w, EReal.coe_lt_coe_iff]; dsimp [c]; linarith
  obtain ⟨P₁, hP₁, Q₁, hQ₁, hPQ₁⟩ := Filter.eventually_prod_iff.1
    (eventually_lt_of_limsup_lt (by simpa [clarkeDirDeriv_def] using hwG_lt))
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hP₁
  obtain ⟨r₃, hr₃, hball₃⟩ := Metric.mem_nhds_iff.1 hU
  rw [← (isLocallyLipschitzWithAt_infDist S x).coe_toReal_clarkeDirDeriv w, EReal.coe_nonpos]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := min (ε / 2) (c / (2 * (KG + 1)))
  have hδ : 0 < δ := lt_min (half_pos hε) (div_pos hc (by positivity))
  have hwΩ_lt : clarkeDirDeriv (fun y : E ↦ Metric.infDist y Ω) x w < (δ : EReal) := by
    rw [hwΩ.2]; exact EReal.coe_pos.2 hδ
  obtain ⟨P₂, hP₂, Q₂, hQ₂, hPQ₂⟩ := Filter.eventually_prod_iff.1
    (eventually_lt_of_limsup_lt (by simpa [clarkeDirDeriv_def] using hwΩ_lt))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 hP₂
  let r₀ : ℝ := min r₁ (min r₂ r₃)
  have hr₀ : 0 < r₀ := lt_min hr₁ (lt_min hr₂ hr₃)
  have hQ := hQ₁.and (hQ₂.and (nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hr₀ (by positivity :
    0 < 6 * (‖w‖ + δ + ε / 2 + 1))))))
  have hdir_le : clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x w ≤ (ε : EReal) := by
    rw [clarkeDirDeriv_def]; refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x (div_pos hr₀ (by norm_num : (0 : ℝ) < 6)))
      hQ, prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))]
      with p ⟨hy_ball, ht1, ht2, ht_small⟩ ⟨_, (hp2_pos : 0 < p.2)⟩
    have hy_dist : dist p.1 x < r₀ / 6 := Metric.mem_ball.1 hy_ball
    have h_prod : p.2 * (‖w‖ + δ + ε / 2 + 1) < r₀ / 6 := by
      rw [← lt_div_iff₀ (by positivity : 0 < ‖w‖ + δ + ε / 2 + 1)]
      exact ht_small.trans_eq (div_div r₀ 6 _).symm
    have ht_w : p.2 * ‖w‖ < r₀ / 6 :=
      (mul_le_mul_of_nonneg_left (by linarith) hp2_pos.le).trans_lt h_prod
    have h_eps_t : p.2 * (ε / 2) < r₀ / 6 :=
      (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg w]) hp2_pos.le).trans_lt h_prod
    have h_delta_t : p.2 * δ < r₀ / 6 :=
      (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg w]) hp2_pos.le).trans_lt h_prod
    obtain ⟨z, hzS, hdz⟩ := (Metric.infDist_lt_iff ⟨x, hxS⟩).1
      (lt_add_of_pos_right (Metric.infDist p.1 S) (mul_pos hp2_pos (half_pos hε)))
    have hz_dist : dist z x < r₀ / 2 := by
      have htri := dist_triangle z p.1 x; rw [dist_comm z p.1] at htri
      linarith [Metric.infDist_le_dist_of_mem (x := p.1) hxS]
    have hG_step := EReal.coe_lt_coe_iff.1 (hPQ₁ (hball₁ (Metric.ball_subset_ball
      (by linarith [min_le_left r₁ (min r₂ r₃)]) hz_dist)) ht1)
    have hΩ_step := EReal.coe_lt_coe_iff.1 (hPQ₂ (hball₂ (Metric.ball_subset_ball
      (by linarith [min_le_right r₁ (min r₂ r₃), min_le_left r₂ r₃]) hz_dist)) ht2)
    rw [Metric.infDist_zero_of_mem hzS.1, sub_zero] at hΩ_step
    obtain ⟨z', hz'Ω, hdz'⟩ := (Metric.infDist_lt_iff ⟨x, hx⟩).1
      ((div_lt_iff₀ hp2_pos).1 hΩ_step)
    have hzw_dist : dist (z + p.2 • w) x < 2 * r₀ / 3 := by
      rw [dist_eq_norm, show z + p.2 • w - x = (z - x) + p.2 • w by abel]
      have h1 : ‖z - x‖ < r₀ / 2 := by simpa [dist_eq_norm] using hz_dist
      have h2 : ‖p.2 • w‖ = p.2 * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hp2_pos.le]
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hr₃_le : r₀ ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
    have hz'_dist : dist z' x < r₀ := by
      have htri := dist_triangle z' (z + p.2 • w) x
      rw [dist_comm z' (z + p.2 • w)] at htri
      linarith [mul_comm δ p.2]
    have hGz'_le : G z' ≤ 0 := by
      have hlip_z : |G z' - G (z + p.2 • w)| ≤ KG * ‖z' - (z + p.2 • w)‖ :=
        hGlip z' (hball₃ (Metric.ball_subset_ball hr₃_le hz'_dist))
          (z + p.2 • w) (hball₃ (Metric.ball_subset_ball (by linarith) hzw_dist))
      have h1 : G z' - G (z + p.2 • w) ≤ KG * (δ * p.2) := by
        refine (le_abs_self _).trans (hlip_z.trans ?_)
        rw [← dist_eq_norm']; exact mul_le_mul_of_nonneg_left hdz'.le hKG_nn
      have hKGδ : KG * δ ≤ c / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hKG_nn).trans
        (by calc KG * (c / (2 * (KG + 1))) ≤ (KG + 1) * (c / (2 * (KG + 1))) := by gcongr; linarith
            _ = c / 2 := by field_simp)
      have hG_lt : G (z + p.2 • w) < G z - c * p.2 := by
        linarith [(div_lt_iff₀ hp2_pos).1 hG_step]
      have hGz_le : G z ≤ 0 := hzS.2
      nlinarith
    have hS_zw : Metric.infDist (z + p.2 • w) S < δ * p.2 :=
      (Metric.infDist_le_dist_of_mem (s := S) ⟨hz'Ω, hGz'_le⟩).trans_lt hdz'
    have hS_yw : Metric.infDist (p.1 + p.2 • w) S ≤
        dist p.1 z + Metric.infDist (z + p.2 • w) S := by
      have htri := Metric.infDist_le_infDist_add_dist
        (x := p.1 + p.2 • w) (y := z + p.2 • w) (s := S)
      have hdeq : dist (p.1 + p.2 • w) (z + p.2 • w) = dist p.1 z := by
        simp [dist_eq_norm]
      linarith [hdeq]
    rw [EReal.coe_le_coe_iff, div_le_iff₀ hp2_pos]
    linarith [mul_le_mul_of_nonneg_right (min_le_left (ε / 2) (c / (2 * (KG + 1)))) hp2_pos.le,
      mul_comm δ p.2]
  rw [← (isLocallyLipschitzWithAt_infDist S x).coe_toReal_clarkeDirDeriv w,
    EReal.coe_le_coe_iff] at hdir_le
  linarith

/-- **Hiriart-Urruty intersection rule** under Clarke Slater constraint qualification:
if `x ∈ Ω`, `G x ≤ 0`, `G` is locally Lipschitz at `x`, and there exists
`dBar ∈ distClarkeTangentCone Ω x` with `clarkeDirDeriv G x dBar < 0`, then
`dualClarkeNormalCone (Ω ∩ {y | G y ≤ 0}) x ⊆ dualClarkeNormalCone Ω x + ℝ_+ * ∂_C G(x)`.

This differs from [paperlib2026i] by using existing weak-dual evaluation separation and
direct bipolar inequalities without alternate weak-star closure or polar objects.
-/
@[main_result, cite paperlib2026i (relation := adapted)]
theorem dualClarkeNormalCone_inter_le_zero_subset {Ω : Set E} {G : E → ℝ} {x : E}
    (hx : x ∈ Ω) (hxG : G x ≤ 0) (hG : IsLocallyLipschitzAt G x)
    (hCQ : ∃ dBar ∈ distClarkeTangentCone Ω x, clarkeDirDeriv G x dBar < 0) :
    dualClarkeNormalCone (Ω ∩ {y : E | G y ≤ 0}) x ⊆
      dualClarkeNormalCone Ω x +
        {ζ : StrongDual ℝ E | ∃ r : ℝ, 0 ≤ r ∧ ∃ η ∈ clarkeSubdiff G x, r • η = ζ} := by
  let S : Set E := Ω ∩ {y : E | G y ≤ 0}
  let N : Set (StrongDual ℝ E) := dualClarkeNormalCone Ω x
  let C : Set (StrongDual ℝ E) :=
    {ζ : StrongDual ℝ E | ∃ r : ℝ, 0 ≤ r ∧ ∃ η ∈ clarkeSubdiff G x, r • η = ζ}
  rcases lt_or_eq_of_le hxG with hx_lt | hx_eq
  · rw [dualClarkeNormalCone_inter_le_zero_eq_of_lt hx hx_lt hG.continuousAt]
    intro ξ hξ; obtain ⟨η₀, hη₀⟩ := hG.nonempty_clarkeSubdiff
    exact Set.mem_add.2 ⟨ξ, hξ, 0, ⟨0, le_rfl, η₀, hη₀, zero_smul ℝ η₀⟩, add_zero ξ⟩
  · obtain ⟨KG, hKG⟩ := hG; obtain ⟨dBar, hdBar_tan, hdBar_lt⟩ := hCQ
    have htan_sub : distClarkeTangentCone Ω x ∩ {v : E | clarkeDirDeriv G x v ≤ 0} ⊆
        distClarkeTangentCone S x := by
      intro v ⟨hvΩ, hvG⟩
      have hseq : ∀ n : ℕ, v + ((1 : ℝ) / ((n : ℝ) + 1)) • dBar ∈ distClarkeTangentCone S x :=
        fun n ↦ by
          have ht : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          refine distClarkeTangentCone_inter_subset_of_lt hx hx_eq hKG.isLocallyLipschitzAt
            (add_mem_distClarkeTangentCone hvΩ (smul_mem_distClarkeTangentCone ht.le hdBar_tan)) ?_
          have hsum := hKG.clarkeDirDeriv_add_le v ((1 / ((n : ℝ) + 1)) • dBar)
          rw [clarkeDirDeriv_smul_right_of_pos G x dBar ht] at hsum
          have hlt_r : (clarkeDirDeriv G x dBar).toReal < 0 := by
            rwa [← hKG.coe_toReal_clarkeDirDeriv dBar, ← EReal.coe_zero,
              EReal.coe_lt_coe_iff] at hdBar_lt
          have hprod : (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : EReal) * clarkeDirDeriv G x dBar < 0 := by
            rw [← hKG.coe_toReal_clarkeDirDeriv dBar, ← EReal.coe_mul, ← EReal.coe_zero,
              EReal.coe_lt_coe_iff]
            exact mul_neg_of_pos_of_neg ht hlt_r
          exact hsum.trans_lt ((add_le_add hvG le_rfl).trans_lt (by simpa using hprod))
      have htend : Tendsto (fun n : ℕ ↦ v + ((1 : ℝ) / ((n : ℝ) + 1)) • dBar) atTop
          (𝓝 (v + (0 : ℝ) • dBar)) :=
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.smul_const dBar)
      rw [zero_smul, add_zero] at htend
      exact (isClosed_distClarkeTangentCone S x).mem_of_tendsto htend (Eventually.of_forall hseq)
    have hC_conv : Convex ℝ C := by
      rintro _ ⟨r₁, hr₁, η₁, hη₁, rfl⟩ _ ⟨r₂, hr₂, η₂, hη₂, rfl⟩ a b ha hb hab
      rcases eq_or_lt_of_le (add_nonneg (mul_nonneg ha hr₁) (mul_nonneg hb hr₂)) with hr0 | hr_pos
      · have h1 : a * r₁ = 0 := by linarith [mul_nonneg ha hr₁, mul_nonneg hb hr₂]
        have h2 : b * r₂ = 0 := by linarith [mul_nonneg ha hr₁, mul_nonneg hb hr₂]
        exact ⟨0, le_rfl, η₁, hη₁, by rw [zero_smul, smul_smul, smul_smul, h1, h2,
          zero_smul, zero_smul, add_zero]⟩
      · let r : ℝ := a * r₁ + b * r₂
        refine ⟨r, hr_pos.le, ((a * r₁) / r) • η₁ + ((b * r₂) / r) • η₂,
          convex_clarkeSubdiff G x hη₁ hη₂ (div_nonneg (mul_nonneg ha hr₁) hr_pos.le)
            (div_nonneg (mul_nonneg hb hr₂) hr_pos.le) (by dsimp [r]; field_simp [hr_pos.ne']), ?_⟩
        rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          mul_div_cancel₀ _ hr_pos.ne', mul_div_cancel₀ _ hr_pos.ne']
    have hNC_conv : Convex ℝ (N + C) := (convex_dualClarkeNormalCone Ω x).add hC_conv
    have hNC_closed : IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' (N + C)) := by
      let WN : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' N
      let WC : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' C
      have hWN_cl : IsClosed WN := isClosed_preimage_toStrongDual_dualClarkeNormalCone Ω x
      have heq_pre : (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' (N + C) = WN + WC := by
        ext φ
        refine ⟨fun ⟨ν, hν, ζ, hζ, hsum⟩ ↦ ⟨StrongDual.toWeakDual ν,
              by simpa [WN, WeakDual.toWeakDual_toStrongDual] using hν, StrongDual.toWeakDual ζ,
              by simpa [WC, WeakDual.toWeakDual_toStrongDual] using hζ,
              WeakDual.toStrongDual.injective (by simpa [map_add] using hsum)⟩,
          fun ⟨ν, hν, ζ, hζ, hsum⟩ ↦ ⟨WeakDual.toStrongDual ν, hν, WeakDual.toStrongDual ζ, hζ,
            by rw [← hsum, map_add]⟩⟩
      rw [heq_pre, ← closure_subset_iff_isClosed]; intro φ₀ hφ₀
      let U : Set (WeakDual ℝ E) := {φ : WeakDual ℝ E | φ₀ dBar - 1 < φ dBar}
      let H : Set (WeakDual ℝ E) := {φ : WeakDual ℝ E | φ₀ dBar - 1 ≤ φ dBar}
      have hφ₀_UH : φ₀ ∈ closure ((WN + WC) ∩ H) := mem_closure_iff_nhds.2 fun V hV ↦ by
        obtain ⟨y, hyVU, hyW⟩ := mem_closure_iff_nhds.1 hφ₀ (V ∩ U)
          (Filter.inter_mem hV ((isOpen_Ioi.preimage (WeakDual.eval_continuous dBar)).mem_nhds
            (show φ₀ dBar - 1 < φ₀ dBar by linarith)))
        exact ⟨y, hyVU.1, hyW, show φ₀ dBar - 1 ≤ y dBar from le_of_lt hyVU.2⟩
      set δ : ℝ := -(clarkeDirDeriv G x dBar).toReal
      have hδ : 0 < δ := by
        have hlt_r : (clarkeDirDeriv G x dBar).toReal < 0 := by
          rwa [← hKG.coe_toReal_clarkeDirDeriv dBar, ← EReal.coe_zero,
            EReal.coe_lt_coe_iff] at hdBar_lt
        dsimp [δ]; linarith
      let R : ℝ := max 0 ((1 - φ₀ dBar) / δ)
      let KR : Set (WeakDual ℝ E) := (fun p : ℝ × WeakDual ℝ E ↦ p.1 • p.2) ''
        (Set.Icc 0 R ×ˢ (StrongDual.toWeakDual '' clarkeSubdiff G x))
      have hWKR_cl : IsClosed ((WN + KR) ∩ H) :=
        (hWN_cl.add_right_of_isCompact ((isCompact_Icc.prod
          (isCompact_toWeakDual_clarkeSubdiff hKG)).image continuous_smul)).inter
          (isClosed_Ici.preimage (WeakDual.eval_continuous dBar))
      have heq_inter : (WN + WC) ∩ H = (WN + KR) ∩ H := by
        refine Subset.antisymm (fun φ ⟨⟨ν, hν, ζ, hζ, hsum⟩, hH⟩ ↦ ⟨?_, hH⟩)
          (fun φ ⟨⟨ν, hν, ζ, hζ, hsum⟩, hH⟩ ↦ ⟨⟨ν, hν, ζ, ?_, hsum⟩, hH⟩)
        · obtain ⟨r, hr0, η, hη, hrη⟩ := hζ
          have hν_le : ν dBar ≤ 0 := (mem_dualClarkeNormalCone_iff.1 hν).2 dBar hdBar_tan
          have hη_le : η dBar ≤ -δ := by
            have := ((mem_clarkeSubdiff_iff.1 hη dBar).trans_eq
              (hKG.coe_toReal_clarkeDirDeriv dBar).symm)
            rw [EReal.coe_le_coe_iff] at this; dsimp [δ]; linarith
          have hζ_eq : ζ = r • StrongDual.toWeakDual η := WeakDual.toStrongDual.injective
            (by rw [map_smul, StrongDual.toStrongDual_toWeakDual, hrη])
          have hφ_bd : φ₀ dBar - 1 ≤ ν dBar + r * η dBar := by
            have h1 : φ₀ dBar - 1 ≤ φ dBar := hH
            rw [← hsum, hζ_eq] at h1; exact h1
          have h_rη : r * η dBar ≤ r * (-δ) := mul_le_mul_of_nonneg_left hη_le hr0
          have hr_le : r ≤ R := le_max_of_le_right ((le_div_iff₀ hδ).2 (by linarith))
          exact ⟨ν, hν, ζ, ⟨(r, StrongDual.toWeakDual η), ⟨⟨hr0, hr_le⟩, η, hη, rfl⟩,
            hζ_eq.symm⟩, hsum⟩
        · obtain ⟨⟨r, η⟩, ⟨⟨hr0, _⟩, η', hη', rfl⟩, rfl⟩ := hζ
          exact ⟨r, hr0, η', hη', by rw [map_smul, StrongDual.toStrongDual_toWeakDual]⟩
      rw [heq_inter, hWKR_cl.closure_eq] at hφ₀_UH
      exact (Set.inter_subset_left.trans (Set.add_subset_add Subset.rfl (by
        rintro _ ⟨⟨r, η⟩, ⟨⟨hr0, _⟩, η', hη', rfl⟩, rfl⟩
        exact ⟨r, hr0, η', hη', by rw [map_smul, StrongDual.toStrongDual_toWeakDual]⟩))) hφ₀_UH
    intro ζ hζ; by_contra hnot
    have hconv_weak : Convex ℝ
        ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' (N + C)) :=
      hNC_conv.linear_preimage WeakDual.toStrongDual.toLinearMap
    obtain ⟨v, u, hlt_weak, hu_lt⟩ :=
      WeakDual.exists_eval_strict_sep_of_not_mem hconv_weak hNC_closed hnot
    have hlt : ∀ η ∈ N + C, η v < u := fun η hη ↦
      hlt_weak (StrongDual.toWeakDual η) hη
    change u < ζ v at hu_lt
    have h0_N : (0 : StrongDual ℝ E) ∈ N := zero_mem_dualClarkeNormalCone_iff.2 (subset_closure hx)
    have h0_C : (0 : StrongDual ℝ E) ∈ C :=
      let ⟨η₀, hη₀⟩ := hKG.nonempty_clarkeSubdiff; ⟨0, le_rfl, η₀, hη₀, zero_smul ℝ η₀⟩
    have hu_pos : 0 < u := by simpa using hlt 0 (by simpa using Set.add_mem_add h0_N h0_C)
    have hv_tan : v ∈ distClarkeTangentCone Ω x := by
      refine mem_of_forall_dual_nonpos
        (zero_mem_distClarkeTangentCone_iff.2 (subset_closure hx))
        (isClosed_distClarkeTangentCone Ω x) (convex_distClarkeTangentCone Ω x)
        (fun c hc w hw ↦ smul_mem_distClarkeTangentCone hc hw) fun ν hν ↦ ?_
      by_contra hpos; push Not at hpos
      have hstrict := hlt ((u / ν v) • ν + 0) (Set.add_mem_add
        (smul_mem_dualClarkeNormalCone (div_nonneg hu_pos.le hpos.le) ⟨subset_closure hx, hν⟩)
        h0_C)
      rw [add_zero, smul_apply, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hstrict
      exact lt_irrefl u hstrict
    have hv_G : clarkeDirDeriv G x v ≤ 0 := by
      obtain ⟨η₀, hη₀, heq⟩ := hKG.exists_mem_clarkeSubdiff_apply_eq v
      rw [← heq, EReal.coe_nonpos]
      by_contra hpos; push Not at hpos
      have hstrict := hlt (0 + (u / η₀ v) • η₀) (Set.add_mem_add h0_N
        ⟨u / η₀ v, div_nonneg hu_pos.le hpos.le, η₀, hη₀, rfl⟩)
      rw [zero_add, smul_apply, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hstrict
      exact lt_irrefl u hstrict
    linarith [(mem_dualClarkeNormalCone_iff.1 hζ).2 v (htan_sub ⟨hv_tan, hv_G⟩)]

/-- **Constructed Clarke KKT witnesses.** A locally Lipschitz objective minimized locally
on one locally Lipschitz inequality and an arbitrary base set admits actual objective and
constraint gradients, a base-set Clarke normal, and a nonnegative complementary multiplier.
Strict Clarke tangent descent is required only when the inequality is active. -/
@[main_result, folklore]
theorem exists_clarke_kkt_of_isLocalMinOn {Ω : Set E} {f G : E → ℝ} {x : E}
    (hx : x ∈ Ω) (hxG : G x ≤ 0) (hf : IsLocallyLipschitzAt f x)
    (hG : IsLocallyLipschitzAt G x)
    (hmin : IsLocalMinOn f (Ω ∩ {y : E | G y ≤ 0}) x)
    (hCQ : G x = 0 → ∃ d ∈ distClarkeTangentCone Ω x, clarkeDirDeriv G x d < 0) :
    ∃ ξ ∈ clarkeSubdiff f x, ∃ ν ∈ dualClarkeNormalCone Ω x,
      ∃ η ∈ clarkeSubdiff G x, ∃ r : ℝ,
        0 ≤ r ∧ r * G x = 0 ∧ ξ + ν + r • η = 0 := by
  obtain ⟨ξ, hξ, ζ, hζ, hstat⟩ :=
    zero_mem_clarkeSubdiff_add_dualClarkeNormalCone_of_isLocalMinOn
      (S := Ω ∩ {y : E | G y ≤ 0}) ⟨hx, hxG⟩ hf hmin
  rcases lt_or_eq_of_le hxG with hlt | heq
  · rw [dualClarkeNormalCone_inter_le_zero_eq_of_lt hx hlt hG.continuousAt] at hζ
    obtain ⟨η, hη⟩ := hG.nonempty_clarkeSubdiff
    exact ⟨ξ, hξ, ζ, hζ, η, hη, 0, le_rfl, by simp, by simpa using hstat⟩
  · obtain ⟨ν, hν, _, ⟨r, hr, η, hη, rfl⟩, hsum⟩ :=
      dualClarkeNormalCone_inter_le_zero_subset hx hxG hG (hCQ heq) hζ
    refine ⟨ξ, hξ, ν, hν, η, hη, r, hr, by rw [heq, mul_zero], ?_⟩
    calc
      ξ + ν + r • η = ξ + (ν + r • η) := add_assoc _ _ _
      _ = ξ + ζ := congrArg (ξ + ·) hsum
      _ = 0 := hstat

/-- **Finite-family Clarke KKT construction.** At a feasible locally Lipschitz constrained
local minimum, one common tangent direction strictly decreasing every active inequality
constructs objective and branch gradients, a base-set normal, and complementary nonnegative
multipliers. The family may be empty. The base set need not be convex or closed. -/
@[main_result, folklore]
theorem exists_clarke_kkt_finset_of_isLocalMinOn {ι : Type*} (s : Finset ι)
    {Ω : Set E} {f : E → ℝ} {g : ι → E → ℝ} {x : E}
    (hx : x ∈ Ω) (hxg : ∀ i ∈ s, g i x ≤ 0) (hf : IsLocallyLipschitzAt f x)
    (hg : ∀ i ∈ s, IsLocallyLipschitzAt (g i) x)
    (hmin : IsLocalMinOn f (Ω ∩ {y : E | ∀ i ∈ s, g i y ≤ 0}) x)
    (hCQ : (∃ i ∈ s, g i x = 0) → ∃ d ∈ distClarkeTangentCone Ω x,
      ∀ i ∈ s, g i x = 0 → clarkeDirDeriv (g i) x d < 0) :
    ∃ ξ ∈ clarkeSubdiff f x, ∃ ν ∈ dualClarkeNormalCone Ω x,
      ∃ (μ : ι → ℝ) (z : ι → StrongDual ℝ E),
        (∀ i ∈ s, z i ∈ clarkeSubdiff (g i) x) ∧
        (∀ i ∈ s, 0 ≤ μ i) ∧ (∀ i ∈ s, μ i * g i x = 0) ∧
        ξ + ν + ∑ i ∈ s, μ i • z i = 0 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have hminΩ : IsLocalMinOn f Ω x := by simpa using hmin
    obtain ⟨ξ, hξ, ν, hν, hstat⟩ :=
      zero_mem_clarkeSubdiff_add_dualClarkeNormalCone_of_isLocalMinOn hx hf hminΩ
    exact ⟨ξ, hξ, ν, hν, 0, 0, by simp, by simp, by simp, by simpa using hstat⟩
  · let M : E → ℝ := fun y ↦ s.sup' hs fun i ↦ g i y
    have hpoint (y : E) : (∀ i ∈ s, g i y ≤ 0) ↔ M y ≤ 0 :=
      (Finset.sup'_le_iff hs (fun i ↦ g i y)).symm
    have hset : {y : E | ∀ i ∈ s, g i y ≤ 0} = {y | M y ≤ 0} := by
      ext y
      exact hpoint y
    rw [hset] at hmin
    have hMCQ : M x = 0 → ∃ d ∈ distClarkeTangentCone Ω x, clarkeDirDeriv M x d < 0 := by
      intro hM0
      obtain ⟨i, hi, hix⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ g j x)
      change M x = g i x at hix
      obtain ⟨d, hd, hdesc⟩ := hCQ ⟨i, hi, hix.symm.trans hM0⟩
      refine ⟨d, hd, clarkeDirDeriv_finset_sup'_lt_of_active hs hg ?_⟩
      intro j hj hjx
      exact hdesc j hj (hjx.trans hM0)
    obtain ⟨ξ, hξ, ν, hν, η, hη, r, hr, hcomp, hstat⟩ :=
      exists_clarke_kkt_of_isLocalMinOn hx ((hpoint x).mp hxg) hf
        (isLocallyLipschitzAt_finset_sup' hs hg) hmin hMCQ
    obtain ⟨w, z, hw, _, hcompw, hz, hrepr⟩ := clarkeSubdiff_sup'_subset hs hg hη
    refine ⟨ξ, hξ, ν, hν, (fun i ↦ r * w i), z, hz,
      (fun i hi ↦ mul_nonneg hr (hw i hi)), ?_, ?_⟩
    · intro i hi
      have hcwi := hcompw i hi
      change w i * (g i x - M x) = 0 at hcwi
      change r * w i * g i x = 0
      calc
        r * w i * g i x = r * (w i * (g i x - M x)) + w i * (r * M x) := by ring
        _ = 0 := by rw [hcwi, hcomp]; ring
    · have hrη : r • η = ∑ i ∈ s, (r * w i) • z i := by
        rw [hrepr, Finset.smul_sum]
        simp only [smul_smul]
      rw [← hrη]
      exact hstat

end OptimizationDynamics.VariationalAnalysis
