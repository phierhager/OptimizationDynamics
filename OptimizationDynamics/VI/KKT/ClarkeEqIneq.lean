/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.RobinsonUrsescu
public import OptimizationDynamics.VI.KKT.ConstraintQualifications
import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Foundations.Analysis.Calculus.TangentCone
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeGeometry
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeConstraints

/-!
# Clarke equality-inequality KKT and Zowe–Kurcyusz / Robinson regularity (`6.03`)

Bridges smooth constraint qualifications (`ConstraintQualifications`), nonsmooth Clarke calculus
(`ClarkeConstraints`), and Banach-space Robinson–Ursescu stability (`RobinsonUrsescu`):

1. **Clarke equality-and-inequality KKT on arbitrary real normed spaces**:
   - `ker_subset_distClarkeTangentCone_eqSet`: if `h : J → E → ℝ` has strictly Fréchet
     differentiable components with linearly independent derivatives `h' j` at `x`, then
     `⋂ j, ker (h' j) ⊆ distClarkeTangentCone {y | ∀ j, h j y = 0} x` (proved via a uniform
     finite-dimensional Banach contraction without assuming completeness of `E`).
   - `dualClarkeNormalCone_eqSet_subset_span`: `N_C({h = 0}, x) ⊆ span {h' j}`.
   - `exists_clarke_eq_ineq_kkt_of_isLocalMinOn`: for locally Lipschitz objective `f` and
     inequalities `g i`, strictly differentiable equalities `h j` with linearly independent
     derivatives, and one common strict Clarke descent direction in `⋂ j, ker (h' j)` for active
     inequalities, there exist `ξ ∈ ∂_C f(x)`, `z i ∈ ∂_C g_i(x)`, `lam j ∈ ℝ`, and `μ i ≥ 0`
     with `μ i * g i x = 0` and `ξ + ∑ j, lam j • h' j + ∑ i, μ i • z i = 0`.
2. **Zowe–Kurcyusz / Robinson constraint qualification on real Banach spaces**:
   - `IsZoweKurcyuszCQ`: algebraic interior regularity
     `0 ∈ core (⋃ d ∈ cone(s - x), g' d - cone(K - g x))` for closed convex `s ⊆ E` and closed
     convex cone `K ⊆ Y`.
   - `zowe_kurcyusz_tangent_linearization`: via `robinson_generalized_equation_stability`,
     `{d ∈ cone(s - x) | g' d ∈ cone(K - g x)} ⊆ posTangentConeAt (s ∩ g ⁻¹' K) x`, and
     hence every local minimizer satisfies the linearized variational inequality
     `∀ d ∈ posTangentConeAt s x, g' d ∈ cone(K - g x) → 0 ≤ f' d`
     (`zowe_kurcyusz_first_order_necessary`).
   - `isZoweKurcyuszCQ_eq_ineq_iff_isMFCQ`: exact equivalence between Zowe–Kurcyusz / Robinson
     regularity for `s = univ, K = {0}^J × (-ℝ_+^I)` and `IsMFCQ`.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace OptimizationDynamics.VI

section ClarkeEqIneq

variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

omit [Fintype J] in
/-- Every direction in `⋂ j, ker (h' j)` lies in the Clarke tangent cone of the equality set
`Ω = {y | ∀ j, h j y = 0}` when `h` is strictly differentiable at `x` with linearly independent
derivatives `h'`. No completeness or finite-dimension assumption on `E` is required. -/
theorem ker_subset_distClarkeTangentCone_eqSet [Finite J]
    {h : J → E → ℝ} {h' : J → StrongDual ℝ E} {x d : E}
    (hx : ∀ j, h j x = 0)
    (hh : ∀ j, HasStrictFDerivAt (h j) (h' j) x)
    (hli : LinearIndependent ℝ h')
    (hd : ∀ j, h' j d = 0) :
    d ∈ VariationalAnalysis.distClarkeTangentCone {y : E | ∀ j, h j y = 0} x := by
  classical
  have := Fintype.ofFinite J
  set Ω : Set E := {y : E | ∀ j, h j y = 0}
  have hxΩ : x ∈ Ω := hx
  rw [VariationalAnalysis.mem_distClarkeTangentCone_iff_le_zero (subset_closure hxΩ)]
  have hlip_d : VariationalAnalysis.IsLocallyLipschitzWithAt 1
      (fun y : E ↦ Metric.infDist y Ω) x :=
    (VariationalAnalysis.isLocallyLipschitzWithAt_iff).2 ⟨zero_le_one, univ, univ_mem,
      fun y _ z _ ↦ by
        simpa [one_mul, dist_eq_norm, Real.dist_eq] using
          (Metric.lipschitz_infDist_pt Ω).dist_le_mul y z⟩
  rw [← hlip_d.coe_toReal_clarkeDirDeriv d, EReal.coe_nonpos]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hJ : IsEmpty J
  · have hΩ_univ : Ω = univ := by ext y; simp [Ω]
    have h0 : VariationalAnalysis.clarkeDirDeriv (fun y : E ↦ Metric.infDist y Ω) x d = 0 := by
      rw [VariationalAnalysis.clarkeDirDeriv_def, hΩ_univ]
      have hfun : (fun p : E × ℝ ↦
          (((Metric.infDist (p.1 + p.2 • d) univ - Metric.infDist p.1 univ) / p.2 : ℝ) : EReal)) =
          fun _ ↦ (0 : EReal) := by
        ext p
        simp [Metric.infDist_zero_of_mem (mem_univ _)]
      rw [hfun, limsup_const]
    rw [h0]; simpa using hε.le
  have : Nonempty J := not_isEmpty_iff.mp hJ
  obtain ⟨R, hR⟩ := exists_right_inverse_of_linearIndependent hli
  have hR_norm_pos : 0 < ‖R‖ + 1 := by positivity
  set δ : ℝ := min (1 / (2 * (‖R‖ + 1))) (ε / (4 * (‖R‖ + 1) * (‖d‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hstrict_j (j : J) : ∀ᶠ p : E × E in 𝓝 (x, x),
      |h j p.1 - h j p.2 - h' j (p.1 - p.2)| ≤ δ * ‖p.1 - p.2‖ := by
    simpa [Real.norm_eq_abs] using (hh j).isLittleO.def hδ_pos
  have hstrict_all : ∀ᶠ p : E × E in 𝓝 (x, x), ∀ j : J,
      |h j p.1 - h j p.2 - h' j (p.1 - p.2)| ≤ δ * ‖p.1 - p.2‖ :=
    Filter.eventually_all.mpr hstrict_j
  obtain ⟨r, hr_pos, hr_spec⟩ := Metric.eventually_nhds_iff.mp hstrict_all
  have hH_lip (p q : E) (hp : dist p x < r) (hq : dist q x < r) :
      ‖(fun j ↦ h j p - h j q - h' j (p - q))‖ ≤ δ * ‖p - q‖ := by
    have hpq : dist (p, q) (x, x) < r := by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hp, hq⟩
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hδ_pos.le (norm_nonneg _))]
    intro j
    simpa [Real.norm_eq_abs] using hr_spec hpq j
  -- Prove uniform distance bound on `Ω ∩ ball x (r / 3)`.
  have hproj (y : E) (t : ℝ) (hy_Ω : y ∈ Ω) (hy_ball : dist y x < r / 3)
      (ht_pos : 0 < t) (ht_small : t * (‖d‖ + ε / 2 + 1) < r / 3) :
      Metric.infDist (y + t • d) Ω ≤ (ε / 2) * t := by
    set ρ : ℝ := (ε / (2 * (‖R‖ + 1))) * t
    have hρ_nn : 0 ≤ ρ := by positivity
    let B : Set (J → ℝ) := Metric.closedBall 0 ρ
    have hB_mem (w : J → ℝ) (hw : w ∈ B) : dist (y + t • d + R w) x < r := by
      have hw_n : ‖w‖ ≤ ρ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hw
      have hRw : ‖R w‖ ≤ (ε / 2) * t := by
        calc ‖R w‖ ≤ ‖R‖ * ‖w‖ := R.le_opNorm w
          _ ≤ (‖R‖ + 1) * ρ := by
              nlinarith [norm_nonneg R, norm_nonneg w]
          _ = (ε / 2) * t := by dsimp [ρ]; field_simp [hR_norm_pos.ne']
      rw [dist_eq_norm, show y + t • d + R w - x = (y - x) + t • d + R w by abel]
      have h1 : ‖y - x‖ < r / 3 := by simpa [dist_eq_norm] using hy_ball
      have h2 : ‖t • d‖ = t * ‖d‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc ‖(y - x) + t • d + R w‖
          ≤ ‖y - x‖ + ‖t • d‖ + ‖R w‖ := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ < r / 3 + t * ‖d‖ + (ε / 2) * t := by linarith
        _ ≤ r / 3 + t * (‖d‖ + ε / 2 + 1) := by linarith
        _ < r := by linarith
    have hytd_ball : dist (y + t • d) x < r := by
      simpa using hB_mem 0 (Metric.mem_closedBall_self hρ_nn)
    let G : (J → ℝ) → (J → ℝ) := fun w j ↦ w j - h j (y + t • d + R w)
    have hG_lip : ∀ w₁ ∈ B, ∀ w₂ ∈ B, ‖G w₁ - G w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by
      intro w₁ hw₁ w₂ hw₂
      have heq (j : J) : (G w₁ - G w₂) j =
          -(h j (y + t • d + R w₁) - h j (y + t • d + R w₂) -
            h' j ((y + t • d + R w₁) - (y + t • d + R w₂))) := by
        have hsub : (y + t • d + R w₁) - (y + t • d + R w₂) = R (w₁ - w₂) := by
          rw [map_sub]; abel
        rw [hsub, hR (w₁ - w₂) j]
        change (w₁ j - h j (y + t • d + R w₁)) - (w₂ j - h j (y + t • d + R w₂)) = _
        simp only [Pi.sub_apply]; ring
      have hG_eq : ‖G w₁ - G w₂‖ =
          ‖(fun j ↦ h j (y + t • d + R w₁) - h j (y + t • d + R w₂) -
            h' j ((y + t • d + R w₁) - (y + t • d + R w₂)))‖ := by
        have : G w₁ - G w₂ = -(fun j ↦ h j (y + t • d + R w₁) - h j (y + t • d + R w₂) -
            h' j ((y + t • d + R w₁) - (y + t • d + R w₂))) := funext heq
        rw [this, norm_neg]
      rw [hG_eq]
      calc _ ≤ δ * ‖(y + t • d + R w₁) - (y + t • d + R w₂)‖ :=
            hH_lip _ _ (hB_mem w₁ hw₁) (hB_mem w₂ hw₂)
        _ = δ * ‖R (w₁ - w₂)‖ := by rw [show (y + t • d + R w₁) - (y + t • d + R w₂) =
            R (w₁ - w₂) by rw [map_sub]; abel]
        _ ≤ δ * (‖R‖ * ‖w₁ - w₂‖) := by gcongr; exact R.le_opNorm _
        _ ≤ δ * ((‖R‖ + 1) * ‖w₁ - w₂‖) := by
            have hle : ‖R‖ * ‖w₁ - w₂‖ ≤ (‖R‖ + 1) * ‖w₁ - w₂‖ := by
              nlinarith [norm_nonneg (w₁ - w₂)]
            exact mul_le_mul_of_nonneg_left hle hδ_pos.le
        _ ≤ (1 / (2 * (‖R‖ + 1))) * ((‖R‖ + 1) * ‖w₁ - w₂‖) := by
            have hd1 : δ ≤ 1 / (2 * (‖R‖ + 1)) := min_le_left _ _
            exact mul_le_mul_of_nonneg_right hd1 (by positivity)
        _ = (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by field_simp [hR_norm_pos.ne']
    have hG0 : ‖G 0‖ ≤ ρ / 2 := by
      have heq : G 0 = -(fun j ↦ h j (y + t • d) - h j y - h' j ((y + t • d) - y)) := by
        ext j
        simp [G, hy_Ω j, add_sub_cancel_left, map_smul, hd j]
      rw [heq, norm_neg]
      calc _ ≤ δ * ‖(y + t • d) - y‖ :=
            hH_lip _ _ hytd_ball (by linarith : dist y x < r)
        _ = δ * (t * ‖d‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ ≤ δ * (t * (‖d‖ + 1)) := by gcongr; linarith
        _ ≤ (ε / (4 * (‖R‖ + 1) * (‖d‖ + 1))) * (t * (‖d‖ + 1)) := by
            have hd2 : δ ≤ ε / (4 * (‖R‖ + 1) * (‖d‖ + 1)) := min_le_right _ _
            exact mul_le_mul_of_nonneg_right hd2 (by positivity)
        _ = ρ / 2 := by
            dsimp [ρ]
            have hd1_pos : (0 : ℝ) < ‖d‖ + 1 := by positivity
            field_simp [hR_norm_pos.ne', hd1_pos.ne']
            ring
    have hmaps : MapsTo G B B := by
      intro w hwB
      have hw : ‖w‖ ≤ ρ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hwB
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖G w‖ = ‖(G w - G 0) + G 0‖ := by abel_nf
        _ ≤ ‖G w - G 0‖ + ‖G 0‖ := norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) * ‖w - 0‖ + ρ / 2 :=
            add_le_add (hG_lip w hwB 0 (Metric.mem_closedBall_self hρ_nn)) hG0
        _ ≤ (1 / 2 : ℝ) * ρ + ρ / 2 := by rw [sub_zero]; gcongr
        _ = ρ := by ring
    have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict G B B) := by
      refine ⟨by norm_num, fun w₁ w₂ ↦ ?_⟩
      change edist (G w₁.1) (G w₂.1) ≤ (1 / 2 : ℝ≥0) * edist w₁.1 w₂.1
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa [dist_eq_norm] using hG_lip w₁.1 w₁.2 w₂.1 w₂.2
    have : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self hρ_nn⟩⟩
    have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
    obtain ⟨wStar, hw_fix, _, _⟩ := hcontr.exists_fixedPoint ⟨0, Metric.mem_closedBall_self hρ_nn⟩
      (edist_ne_top _ _)
    have hw_eq : G wStar.1 = wStar.1 := congrArg Subtype.val hw_fix
    have hmem_Ω : y + t • d + R wStar.1 ∈ Ω := fun j ↦ by
      have := congrFun hw_eq j
      dsimp [G] at this
      linarith
    have hRw_bound : ‖R wStar.1‖ ≤ (ε / 2) * t := by
      have hw_n : ‖wStar.1‖ ≤ ρ := by
        have hw_mem : wStar.1 ∈ Metric.closedBall (0 : J → ℝ) ρ := wStar.2
        rwa [Metric.mem_closedBall, dist_zero_right] at hw_mem
      calc ‖R wStar.1‖ ≤ ‖R‖ * ‖wStar.1‖ := R.le_opNorm _
        _ ≤ (‖R‖ + 1) * ρ := by nlinarith [norm_nonneg R, norm_nonneg wStar.1]
        _ = (ε / 2) * t := by dsimp [ρ]; field_simp [hR_norm_pos.ne']
    calc Metric.infDist (y + t • d) Ω
        ≤ dist (y + t • d) (y + t • d + R wStar.1) := Metric.infDist_le_dist_of_mem hmem_Ω
      _ = ‖R wStar.1‖ := by
          rw [dist_eq_norm, show y + t • d - (y + t • d + R wStar.1) = -R wStar.1 by abel, norm_neg]
      _ ≤ (ε / 2) * t := hRw_bound
  have hdir_le : VariationalAnalysis.clarkeDirDeriv (fun y : E ↦ Metric.infDist y Ω) x d ≤
      (ε : EReal) := by
    rw [VariationalAnalysis.clarkeDirDeriv_def]
    refine ereal_limsup_le_of_eventually_le ?_
    have hQ := nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (Iio_mem_nhds
      (div_pos (div_pos hr_pos (by norm_num : (0 : ℝ) < 9))
        (by positivity : 0 < ‖d‖ + ε / 2 + 1)))
    filter_upwards
      [prod_mem_prod (Metric.ball_mem_nhds x (div_pos hr_pos (by norm_num : (0 : ℝ) < 9))) hQ,
        prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))]
      with p ⟨hy_ball, ht_small⟩ ⟨_, (hp2_pos : 0 < p.2)⟩
    have hy_dist : dist p.1 x < r / 9 := Metric.mem_ball.1 hy_ball
    have hprod : p.2 * (‖d‖ + ε / 2 + 1) < r / 9 := by
      rw [← lt_div_iff₀ (by positivity : 0 < ‖d‖ + ε / 2 + 1)]
      exact ht_small
    obtain ⟨z, hzΩ, hdz⟩ := (Metric.infDist_lt_iff ⟨x, hxΩ⟩).1
      (lt_add_of_pos_right (Metric.infDist p.1 Ω) (mul_pos hp2_pos (half_pos hε)))
    have hz_dist : dist z x < r / 3 := by
      have htri := dist_triangle z p.1 x
      rw [dist_comm z p.1] at htri
      have h1 : Metric.infDist p.1 Ω ≤ dist p.1 x := Metric.infDist_le_dist_of_mem hxΩ
      have h2 : p.2 * (ε / 2) < r / 9 := by
        nlinarith [norm_nonneg d, hp2_pos]
      linarith
    have hpz := hproj z p.2 hzΩ hz_dist hp2_pos (by linarith)
    have htri := Metric.infDist_le_infDist_add_dist (x := p.1 + p.2 • d) (y := z + p.2 • d) (s := Ω)
    have hdeq : dist (p.1 + p.2 • d) (z + p.2 • d) = dist p.1 z := by simp [dist_eq_norm]
    rw [EReal.coe_le_coe_iff, div_le_iff₀ hp2_pos]
    linarith
  rw [← hlip_d.coe_toReal_clarkeDirDeriv d, EReal.coe_le_coe_iff] at hdir_le
  linarith

/-- For strictly differentiable equality constraints `h : J → E → ℝ` with linearly independent
derivatives `h' j`, every Clarke normal to `{y | ∀ j, h j y = 0}` at `x` lies in `span {h' j}`. -/
theorem dualClarkeNormalCone_eqSet_subset_span
    {h : J → E → ℝ} {h' : J → StrongDual ℝ E} {x : E}
    (hx : ∀ j, h j x = 0)
    (hh : ∀ j, HasStrictFDerivAt (h j) (h' j) x)
    (hli : LinearIndependent ℝ h')
    {ν : StrongDual ℝ E}
    (hν : ν ∈ VariationalAnalysis.dualClarkeNormalCone {y : E | ∀ j, h j y = 0} x) :
    ∃ lam : J → ℝ, ν = ∑ j, lam j • h' j := by
  refine dual_mem_span_of_ker_eq h' ν fun d hd ↦ ?_
  have hd_tan := ker_subset_distClarkeTangentCone_eqSet hx hh hli hd
  have hnd_tan := ker_subset_distClarkeTangentCone_eqSet hx hh hli (fun j ↦ by
    rw [map_neg, hd j, neg_zero])
  have hle := (VariationalAnalysis.mem_dualClarkeNormalCone_iff.mp hν).2 d hd_tan
  have hge := (VariationalAnalysis.mem_dualClarkeNormalCone_iff.mp hν).2 (-d) hnd_tan
  simp only [map_neg] at hge
  linarith

/-- **Clarke KKT theorem for locally Lipschitz objective & inequalities with strictly
differentiable equality constraints** `[clarke1990]` on arbitrary real normed spaces `E`.
This statement differs from Theorem 6.1.1 of `[clarke1990]` by using strictly differentiable
equality constraints with linearly independent derivatives and a finite-dimensional contraction to
bound the normal cone of the equality set. -/
@[main_result, cite clarke1990 "Theorem 6.1.1, nonsmooth equality-inequality KKT"
  (relation := adapted)]
theorem exists_clarke_eq_ineq_kkt_of_isLocalMinOn [Fintype I]
    {f : E → ℝ} {h : J → E → ℝ} {g : I → E → ℝ} {h' : J → StrongDual ℝ E} {x : E}
    (hx : x ∈ eqIneqFeasible h g)
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f x)
    (hh : ∀ j, HasStrictFDerivAt (h j) (h' j) x)
    (hg : ∀ i, VariationalAnalysis.IsLocallyLipschitzAt (g i) x)
    (hli : LinearIndependent ℝ h')
    (hmin : IsLocalMinOn f (eqIneqFeasible h g) x)
    (hCQ : (∃ i, g i x = 0) → ∃ d : E, (∀ j, h' j d = 0) ∧
      ∀ i, g i x = 0 → VariationalAnalysis.clarkeDirDeriv (g i) x d < 0) :
    ∃ ξ ∈ VariationalAnalysis.clarkeSubdiff f x,
      ∃ (lam : J → ℝ) (μ : I → ℝ) (z : I → StrongDual ℝ E),
        (∀ i, z i ∈ VariationalAnalysis.clarkeSubdiff (g i) x) ∧
        (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * g i x = 0) ∧
        ξ + ∑ j, lam j • h' j + ∑ i, μ i • z i = 0 := by
  have hset : eqIneqFeasible h g =
      {y : E | ∀ j, h j y = 0} ∩ {y : E | ∀ i ∈ (Finset.univ : Finset I), g i y ≤ 0} := by
    ext y; simp [eqIneqFeasible]
  rw [hset] at hmin
  obtain ⟨ξ, hξ, ν, hν, μ, z, hz, hμ, hcomp, hstat⟩ :=
    VariationalAnalysis.exists_clarke_kkt_finset_of_isLocalMinOn (Finset.univ : Finset I)
      (Ω := {y : E | ∀ j, h j y = 0}) hx.1 (fun i _ ↦ hx.2 i) hf (fun i _ ↦ hg i) hmin
      (by
        intro hact
        obtain ⟨d, hd_h, hd_g⟩ := hCQ (by simpa using hact)
        exact ⟨d, ker_subset_distClarkeTangentCone_eqSet hx.1 hh hli hd_h,
          fun i _ hi ↦ hd_g i hi⟩)
  obtain ⟨lam, hlam⟩ := dualClarkeNormalCone_eqSet_subset_span hx.1 hh hli hν
  refine ⟨ξ, hξ, lam, μ, z, fun i ↦ hz i (Finset.mem_univ i),
    fun i ↦ hμ i (Finset.mem_univ i), fun i ↦ hcomp i (Finset.mem_univ i), ?_⟩
  rw [← hlam]
  exact hstat

end ClarkeEqIneq

section ZoweKurcyusz

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Zowe–Kurcyusz / Robinson constraint qualification** `[zowe1979]`, `[robinson1976]`
for the abstract Banach-space constraint `x ∈ s, g x ∈ K` (where `s ⊆ E` and `K ⊆ Y` are closed
convex sets): `0` lies in the algebraic core of
`⋃ w ∈ s, {v | g x + g' (w - x) - v ∈ K}`. -/
def IsZoweKurcyuszCQ (s : Set E) (K : Set Y) (g : E → Y) (g' : E →L[ℝ] Y) (x : E) : Prop :=
  ConvexAnalysis.IsAlgebraicInterior
    (⋃ w ∈ s, {v : Y | g x + g' (w - x) - v ∈ K}) 0

/-- **Zowe–Kurcyusz / Robinson tangent linearization** `[zowe1979]` on arbitrary real Banach
spaces: if `s ⊆ E` and `K ⊆ Y` are closed convex sets, `x ∈ s`, `g x ∈ K`, `g` is strictly Fréchet
differentiable at `x`, and `IsZoweKurcyuszCQ s K g g' x` holds, then every linearized feasible
direction `d` with `x + t • d ∈ s` and `g x + t • g' d ∈ K` for small `t > 0` lies in
`posTangentConeAt (s ∩ g ⁻¹' K) x`. This statement differs from Theorem 3.1 of `[zowe1979]` by
assuming strict Fréchet differentiability and deriving the tangent inclusion via Robinson
stability. -/
@[main_result, cite zowe1979 "Theorem 3.1, regularity and tangent linearization"
  (relation := adapted)]
theorem zowe_kurcyusz_tangent_linearization
    {s : Set E} {K : Set Y} {g : E → Y} {g' : E →L[ℝ] Y} {x d : E}
    (hs_cl : IsClosed s) (hs_conv : Convex ℝ s)
    (hK_cl : IsClosed K) (hK_conv : Convex ℝ K)
    (hx : x ∈ s) (hgx : g x ∈ K)
    (hg : HasStrictFDerivAt g g' x)
    (hZK : IsZoweKurcyuszCQ s K g g' x)
    (hd_s : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • d ∈ s)
    (hd_K : ∀ᶠ t in 𝓝[>] (0 : ℝ), g x + t • g' d ∈ K) :
    d ∈ posTangentConeAt (s ∩ g ⁻¹' K) x := by
  classical
  let G : E → Set Y := fun w ↦ if w ∈ s then {v : Y | -v ∈ K} else ∅
  have hG_graph : {p : E × Y | p.2 ∈ G p.1} = s ×ˢ {v : Y | -v ∈ K} := by
    ext ⟨w, v⟩; by_cases hw : w ∈ s <;> simp [G, hw]
  have hG_cl : IsClosed {p : E × Y | p.2 ∈ G p.1} := by
    rw [hG_graph]
    exact hs_cl.prod (hK_cl.preimage continuous_neg)
  have hG_conv : Convex ℝ {p : E × Y | p.2 ∈ G p.1} := by
    rw [hG_graph]
    refine hs_conv.prod fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_
    change -(a • v₁ + b • v₂) ∈ K
    rw [neg_add, ← smul_neg, ← smul_neg]
    exact hK_conv hv₁ hv₂ ha hb hab
  have h0G : -g x ∈ G x := by simp [G, hx, hgx]
  have hcore : ConvexAnalysis.IsAlgebraicInterior
      (⋃ w, {v : Y | v - (g x + g' (w - x)) ∈ G w}) 0 := by
    have heq : (⋃ w, {v : Y | v - (g x + g' (w - x)) ∈ G w}) =
        ⋃ w ∈ s, {v : Y | g x + g' (w - x) - v ∈ K} := by
      ext v
      simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨w, hw⟩
        by_cases hws : w ∈ s
        · refine ⟨w, hws, ?_⟩
          simpa only [G, hws, ite_true, mem_ofPred_eq, neg_sub] using hw
        · simp only [G, hws, ite_false, mem_empty_iff_false] at hw
      · rintro ⟨w, hws, hw⟩
        exact ⟨w, by simpa only [G, hws, ite_true, mem_ofPred_eq, neg_sub] using hw⟩
    rwa [heq]
  obtain ⟨ρ, hρ_pos, κ, hκ_pos, hstab⟩ :=
    ConvexAnalysis.robinson_generalized_equation_stability hG_cl hG_conv h0G hg hcore
  have hres_lim : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (x + t • d) - (g x + t • g' d)))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : Y)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0 < ε / (‖d‖ + 1) := div_pos hε (by positivity)
    have hline : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_smul, add_zero] using (tendsto_const_nhds (x := x)).add (ht0.smul_const d)
    have hlo : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ‖g (x + t • d) - g x - g' (t • d)‖ ≤ (ε / (‖d‖ + 1)) * ‖t • d‖ := by
      filter_upwards [hline.eventually (hg.hasFDerivAt.isLittleO.def hε')] with t ht
      simpa only [add_sub_cancel_left] using ht
    filter_upwards [hlo, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le),
      show g (x + t • d) - (g x + t • g' d) = g (x + t • d) - g x - g' (t • d) by
        rw [map_smul]; abel]
    rw [norm_smul, Real.norm_of_nonneg htpos.le] at ht
    calc t⁻¹ * ‖g (x + t • d) - g x - g' (t • d)‖
        ≤ t⁻¹ * ((ε / (‖d‖ + 1)) * (t * ‖d‖)) := by gcongr
      _ = (ε / (‖d‖ + 1)) * ‖d‖ := by field_simp [htpos.ne']
      _ < (ε / (‖d‖ + 1)) * (‖d‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hε'
      _ = ε := div_mul_cancel₀ ε (by positivity)
  let q : ℝ → Y := fun t ↦ g (x + t • d) - (g x + t • g' d)
  have hq_norm : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖q t‖ ≤ ρ := by
    have hq0 : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun t : ℝ ↦ t • (t⁻¹ • q t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [zero_smul] using ht0.smul hres_lim
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    exact hq0.norm.eventually (Iic_mem_nhds (by simpa using hρ_pos))
  have hu_ball : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • d ∈ Metric.closedBall x ρ := by
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      simpa only [zero_smul, add_zero] using (tendsto_const_nhds (x := x)).add (ht0.smul_const d)
    exact (hlim.eventually (Metric.ball_mem_nhds x hρ_pos)).mono fun _ h ↦ h.le
  have hex_sol : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ w : E,
      w ∈ s ∧ g w ∈ K ∧ ‖w - (x + t • d)‖ ≤ κ * ‖q t‖ := by
    filter_upwards [hd_s, hd_K, hq_norm, hu_ball] with t hts htK htq htu
    have hqG : q t - g (x + t • d) ∈ G (x + t • d) := by
      simp only [G, hts, ite_true, mem_ofPred_eq]
      have : -(q t - g (x + t • d)) = g x + t • g' d := by dsimp [q]; abel
      rwa [this]
    have hq_mem : q t ∈ Metric.closedBall (0 : Y) ρ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using htq
    obtain ⟨w, hwG, hwd⟩ := hstab (x + t • d) (q t) 0 htu hqG hq_mem
      (Metric.mem_closedBall_self hρ_pos.le)
    by_cases hws : w ∈ s
    · refine ⟨w, hws, ?_, by simpa [sub_zero] using hwd⟩
      simpa only [G, hws, ite_true, mem_ofPred_eq, zero_sub, neg_neg] using hwG
    · simp only [G, hws, ite_false, mem_empty_iff_false] at hwG
  let y : ℝ → E := fun t ↦ if h : ∃ w : E, w ∈ s ∧ g w ∈ K ∧ ‖w - (x + t • d)‖ ≤ κ * ‖q t‖
    then h.choose else x
  have hy_feas : ∀ᶠ t in 𝓝[>] (0 : ℝ), y t ∈ s ∩ g ⁻¹' K := by
    filter_upwards [hex_sol] with t ht
    have hs := ht.choose_spec
    exact ⟨by simpa [y, ht] using hs.1, by simpa [y, ht] using hs.2.1⟩
  have hy_sec : Tendsto (fun t : ℝ ↦ t⁻¹ • (y t - x)) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [norm_zero, mul_zero] using hres_lim.norm.const_mul κ)
    filter_upwards [hex_sol, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
    have hs := ht.choose_spec.2.2
    have hsub : t⁻¹ • (y t - x) - d = t⁻¹ • (y t - (x + t • d)) := by
      rw [smul_sub, sub_add_eq_sub_sub, smul_sub,
        smul_smul, inv_mul_cancel₀ htpos.ne', one_smul, smul_sub]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
    calc t⁻¹ * ‖y t - (x + t • d)‖
        ≤ t⁻¹ * (κ * ‖q t‖) := by
          gcongr; simpa [y, ht] using hs
      _ = κ * ‖t⁻¹ • q t‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
          ring
  exact VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi hy_feas hy_sec

/-- **First-order necessary condition under Zowe–Kurcyusz / Robinson regularity** `[zowe1979]` on
arbitrary real Banach spaces: at a local minimizer `x` of a differentiable objective `f` over
`s ∩ g ⁻¹' K`, `0 ≤ f' d` for every direction `d` with `x + t • d ∈ s` and `g x + t • g' d ∈ K`
for small `t > 0`. This statement differs from Theorem 3.1 of `[zowe1979]` by expressing the
conclusion in primal directional form rather than dual multiplier form. -/
@[main_result, cite zowe1979 "Theorem 3.1, first-order optimality under Zowe–Kurcyusz regularity"
  (relation := adapted)]
theorem zowe_kurcyusz_first_order_necessary
    {s : Set E} {K : Set Y} {f : E → ℝ} {f' : StrongDual ℝ E}
    {g : E → Y} {g' : E →L[ℝ] Y} {x d : E}
    (hs_cl : IsClosed s) (hs_conv : Convex ℝ s)
    (hK_cl : IsClosed K) (hK_conv : Convex ℝ K)
    (hx : x ∈ s) (hgx : g x ∈ K)
    (hf : HasFDerivAt f f' x) (hg : HasStrictFDerivAt g g' x)
    (hmin : IsLocalMinOn f (s ∩ g ⁻¹' K) x)
    (hZK : IsZoweKurcyuszCQ s K g g' x)
    (hd_s : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • d ∈ s)
    (hd_K : ∀ᶠ t in 𝓝[>] (0 : ℝ), g x + t • g' d ∈ K) :
    0 ≤ f' d := by
  have hd_tan := zowe_kurcyusz_tangent_linearization hs_cl hs_conv hK_cl hK_conv hx hgx hg hZK
    hd_s hd_K
  obtain ⟨t, w, ht_pos, ht_lim, hw_lim, hev⟩ :=
    VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos_eventually.mp hd_tan
  have hmin_ev : ∀ᶠ n in atTop, f x ≤ f (x + t n • w n) := by
    have hlim : Tendsto (fun n ↦ x + t n • w n) atTop (𝓝 x) := by
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (ht_lim.smul hw_lim)
    exact (tendsto_nhdsWithin_iff.mpr ⟨hlim, hev⟩).eventually hmin
  have hsec : Tendsto (fun n ↦ (t n)⁻¹ * (f (x + t n • w n) - f x)) atTop (𝓝 (f' d)) := by
    have hhw : Tendsto (fun n ↦ t n • w n) atTop (𝓝 0) := by
      simpa only [zero_smul] using ht_lim.smul hw_lim
    have herr : Tendsto (fun n ↦ (t n)⁻¹ * (f (x + t n • w n) - f x - f' (t n • w n)))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε' : 0 < ε / (‖d‖ + 2) := div_pos hε (by positivity)
      have hlo : ∀ᶠ n in atTop,
          ‖f (x + t n • w n) - f x - f' (t n • w n)‖ ≤ (ε / (‖d‖ + 2)) * ‖t n • w n‖ := by
        have hxw : Tendsto (fun n ↦ x + t n • w n) atTop (𝓝 x) := by
          simpa only [add_zero] using (tendsto_const_nhds (x := x)).add hhw
        filter_upwards [hxw.eventually (hf.isLittleO.def hε')] with n hn
        simpa only [add_sub_cancel_left] using hn
      have hwb : ∀ᶠ n in atTop, ‖w n‖ < ‖d‖ + 1 :=
        hw_lim.norm.eventually (Iio_mem_nhds (by linarith))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlo.and hwb)
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hN n hn
      have htn : 0 < t n := ht_pos n
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr htn), ← Real.norm_eq_abs]
      rw [norm_smul, Real.norm_of_nonneg htn.le] at h1
      calc (t n)⁻¹ * ‖f (x + t n • w n) - f x - f' (t n • w n)‖
          ≤ (t n)⁻¹ * ((ε / (‖d‖ + 2)) * (t n * ‖w n‖)) := by gcongr
        _ = (ε / (‖d‖ + 2)) * ‖w n‖ := by field_simp [htn.ne']
        _ < (ε / (‖d‖ + 2)) * (‖d‖ + 2) := mul_lt_mul_of_pos_left (by linarith) hε'
        _ = ε := div_mul_cancel₀ ε (by positivity)
    have hsum := herr.add (f'.continuous.continuousAt.tendsto.comp hw_lim)
    rw [zero_add] at hsum
    refine hsum.congr fun n ↦ ?_
    rw [map_smul, smul_eq_mul]; field_simp [(ht_pos n).ne']; dsimp only [Function.comp_def]; ring
  exact ge_of_tendsto hsec (hmin_ev.mono fun n hn ↦
    mul_nonneg (inv_nonneg.mpr (ht_pos n).le) (sub_nonneg.mpr hn))

end ZoweKurcyusz

section ZoweKurcyuszMFCQ

variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype J]

/-- For finite smooth equality and inequality constraints (`s = univ`,
`K = {0}^J × (-ℝ_+^I)`), **`IsZoweKurcyuszCQ` is equivalent to `IsMFCQ`** `[zowe1979]`. -/
@[main_result, cite zowe1979 "Equivalence of Zowe–Kurcyusz regularity and MFCQ"
  (relation := exact)]
theorem isZoweKurcyuszCQ_eq_ineq_iff_isMFCQ
    {h : J → E → ℝ} {g : I → E → ℝ}
    {h' : J → StrongDual ℝ E} {g' : I → StrongDual ℝ E} {x : E}
    (hx : x ∈ eqIneqFeasible h g) :
    let K : Set ((J → ℝ) × (I → ℝ)) := {p | (∀ j, p.1 j = 0) ∧ (∀ i, p.2 i ≤ 0)}
    let mapG : E → (J → ℝ) × (I → ℝ) := fun y ↦ (fun j ↦ h j y, fun i ↦ g i y)
    let mapG' : E →L[ℝ] (J → ℝ) × (I → ℝ) :=
      (ContinuousLinearMap.pi h').prod (ContinuousLinearMap.pi g')
    IsZoweKurcyuszCQ (univ : Set E) K mapG mapG' x ↔ IsMFCQ h' g' g x := by
  classical
  set K : Set ((J → ℝ) × (I → ℝ)) := {p | (∀ j, p.1 j = 0) ∧ (∀ i, p.2 i ≤ 0)}
  set mapG : E → (J → ℝ) × (I → ℝ) := fun y ↦ (fun j ↦ h j y, fun i ↦ g i y)
  set mapG' : E →L[ℝ] (J → ℝ) × (I → ℝ) :=
    (ContinuousLinearMap.pi h').prod (ContinuousLinearMap.pi g')
  constructor
  · intro hZK
    have hli : LinearIndependent ℝ h' := by
      rw [Fintype.linearIndependent_iff]
      intro lam hsum
      by_contra hne
      push Not at hne
      obtain ⟨j₀, hj₀⟩ := hne
      obtain ⟨t, ht_pos, htv⟩ := hZK.2 (lam, 0)
      simp only [zero_add, mem_iUnion, mem_univ, mem_ofPred_eq] at htv
      obtain ⟨w, _, hw⟩ := htv
      have h1 : ∀ j, h' j (w - x) - t * lam j = 0 := fun j ↦ by
        have hj := hw.1 j
        simpa [mapG, mapG', hx.1 j] using hj
      have hval := congrArg (fun ξ : StrongDual ℝ E ↦ ξ (w - x)) hsum
      simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul,
        _root_.zero_apply] at hval
      have hpos : 0 < t * ∑ j, lam j ^ 2 :=
        mul_pos ht_pos (Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
          ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩)
      have heq : t * ∑ j, lam j ^ 2 = ∑ j, lam j * h' j (w - x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := h1 j
        have hlam_eq : h' j (w - x) = t * lam j := sub_eq_zero.mp hj
        rw [hlam_eq]; ring
      linarith
    obtain ⟨t, ht_pos, htv⟩ := hZK.2 (0, fun _ ↦ -1)
    simp only [zero_add, mem_iUnion, mem_univ, mem_ofPred_eq] at htv
    obtain ⟨w, _, hw⟩ := htv
    refine ⟨hli, w - x, fun j ↦ ?_, fun i hi ↦ ?_⟩
    · have hj := hw.1 j
      simpa [mapG, mapG', hx.1 j] using hj
    · have hi' := hw.2 i
      simp [mapG, mapG', hi] at hi'
      rw [map_sub]
      linarith
  · rintro ⟨hli, d₀, hd₀_h, hd₀_g⟩
    refine ⟨?_, fun ⟨u, v⟩ ↦ ?_⟩
    · exact mem_iUnion₂.mpr ⟨x, mem_univ x, by
        simp [K, mapG, mapG', hx.1, hx.2]⟩
    · obtain ⟨w₁, hw₁⟩ := eval_surjective_of_linearIndependent hli u
      let c₁ : ℝ := Finset.univ.sum fun i : I ↦
        if g i x = 0 then (|v i - g' i w₁| + 1) / (-g' i d₀) else 0
      let d₁ : E := w₁ + c₁ • d₀
      have hc₁_ge (i : I) (hi : g i x = 0) :
          (|v i - g' i w₁| + 1) / (-g' i d₀) ≤ c₁ := by
        have hnn : ∀ k ∈ (Finset.univ : Finset I),
            0 ≤ (if g k x = 0 then (|v k - g' k w₁| + 1) / (-g' k d₀) else 0) := by
          intro k _; split_ifs with hk
          · exact div_nonneg (by positivity) (neg_pos.mpr (hd₀_g k hk)).le
          · exact le_rfl
        have hmem := Finset.single_le_sum hnn (Finset.mem_univ i)
        simpa [c₁, hi] using hmem
      have hact_d₁ (i : I) (hi : g i x = 0) : g' i d₁ - v i < 0 := by
        have hneg : 0 < -g' i d₀ := neg_pos.mpr (hd₀_g i hi)
        have h1 := (div_le_iff₀ hneg).mp (hc₁_ge i hi)
        have h3 : g' i d₁ = g' i w₁ + c₁ * g' i d₀ := by
          simp only [d₁, map_add, map_smul, smul_eq_mul]
        have h4 : g' i w₁ - v i ≤ |v i - g' i w₁| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith
      let B : ℝ := 1 + Finset.univ.sum fun i : I ↦
        if g i x < 0 then (|v i - g' i d₁| + 1) / (-g i x) else 0
      have hB_pos : 0 < B := by
        have : 0 ≤ Finset.univ.sum fun i : I ↦
            if g i x < 0 then (|v i - g' i d₁| + 1) / (-g i x) else 0 :=
          Finset.sum_nonneg fun i _ ↦ by
            split_ifs with hi
            · exact div_nonneg (by positivity) (neg_pos.mpr hi).le
            · exact le_rfl
        dsimp [B]; linarith
      refine ⟨B⁻¹, inv_pos.mpr hB_pos, mem_iUnion₂.mpr ⟨x + B⁻¹ • d₁, mem_univ _, ?_, ?_⟩⟩
      · intro j
        simp [mapG, mapG', hx.1 j, d₁, congrFun hw₁ j, hd₀_h j]
      · intro i
        have heq_i : (mapG x + mapG' (x + B⁻¹ • d₁ - x) - (0 + B⁻¹ • (u, v))).2 i =
            g i x + B⁻¹ * g' i d₁ - B⁻¹ * v i := by
          simp [mapG, mapG']
        rw [heq_i]
        rcases lt_or_eq_of_le (hx.2 i) with hlt | heq
        · have hnn : ∀ k ∈ (Finset.univ : Finset I),
              0 ≤ (if g k x < 0 then (|v k - g' k d₁| + 1) / (-g k x) else 0) := by
            intro k _; split_ifs with hk
            · exact div_nonneg (by positivity) (neg_pos.mpr hk).le
            · exact le_rfl
          have hle : (|v i - g' i d₁| + 1) / (-g i x) ≤ B := by
            have h1 := Finset.single_le_sum hnn (Finset.mem_univ i)
            simp only [hlt, ite_true] at h1
            dsimp [B]; linarith
          have hmul : |v i - g' i d₁| + 1 ≤ B * (-g i x) :=
            (div_le_iff₀ (neg_pos.mpr hlt)).mp hle
          have hinv : B⁻¹ * (g' i d₁ - v i) ≤ -g i x := by
            rw [inv_mul_le_iff₀ hB_pos]
            have h4 : g' i d₁ - v i ≤ |v i - g' i d₁| := by
              rw [abs_sub_comm]; exact le_abs_self _
            linarith
          linarith
        · have h := hact_d₁ i heq
          have : B⁻¹ * (g' i d₁ - v i) < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr hB_pos) h
          linarith

end ZoweKurcyuszMFCQ

end OptimizationDynamics.VI
