/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.CalmnessAndErrorBounds
import OptimizationDynamics.Foundations.Analysis.Calculus.FuzzyFrechetSum
import OptimizationDynamics.Foundations.Analysis.ODE.ForwardInvariance
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Analysis.Calculus.VariationalGeometry
import OptimizationDynamics.Foundations.Analysis.Calculus.LimitingSubdiff

/-! # Metric Regularity, Lyusternik–Graves Stability, and Mordukhovich Coderivatives (`2.15`)

Extends `OptimizationDynamics.Prox.CalmnessAndErrorBounds` (`2.16`) with the core regularity and
coderivative theory of Mordukhovich ([mordukhovich2006]):
- `has_metric_regularity_iff_linear_openness`: exact equivalence between metric regularity and
  local linear openness (covering) on arbitrary pseudometric spaces (`0 < κ`).
- `lyusternik_graves_metric_regularity`: stability of metric regularity under Lipschitz
  perturbations on complete metric spaces with normed codomain, achieving the sharp modulus
  `κ / (1 - κ * L)` via contraction iteration (no completeness or finite-dimensionality on `Y`).
- `strong_subregularity_stability_calm`: stability of strong metric subregularity under calm
  single-valued perturbations with sharp modulus `κ / (1 - κ * L)`.
- `mordukhovich_coderivative_necessary`: on arbitrary real normed spaces, metric regularity at
  modulus `κ` implies `‖y*‖ ≤ κ * ‖x*‖` for every `x* ∈ D*F(x₀, y₀)(y*)` (both Fréchet and
  norm-limiting coderivatives), hence `0 ∈ D*F(x₀, y₀)(y*) ⇒ y* = 0`.
- `metric_regularity_iff_coderivative_criterion`: on finite-dimensional real normed spaces with
  locally closed graph, exact equivalence between metric regularity and the Mordukhovich limiting
  coderivative kernel condition (proved via Ekeland + `frechetSubdiff_fuzzy_sum_finiteDimensional`).
-/

@[expose] public section

open Filter Metric Set Topology OptimizationDynamics.VariationalAnalysis
open scoped NNReal

namespace OptimizationDynamics.ConvexAnalysis

section GraphAndOpenness

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Graph `gph F := {(x, y) | y ∈ F x}` of a set-valued map `F : X → Set Y`. -/
def setGraph (F : X → Set Y) : Set (X × Y) := {p : X × Y | p.2 ∈ F p.1}

/-- Linear openness (covering at rate `1 / κ`) of `F : X → Set Y` around `(x₀, y₀)`. -/
def HasLinearOpennessAt (F : X → Set Y) (x₀ : X) (y₀ : Y) (κ : ℝ) : Prop :=
  0 < κ ∧ ∃ δx > 0, ∃ δy > 0,
    ∀ x ∈ ball x₀ δx, ∀ y' ∈ F x, ∀ r > 0,
      ball y₀ δy ∩ ball y' (r / κ) ⊆ ⋃ x' ∈ ball x r, F x'

/-- **Metric regularity ↔ linear openness (covering)** ([mordukhovich2006]).
On arbitrary pseudometric spaces `X, Y` and for every `κ > 0`, `F` is metrically regular at
`(x₀, y₀)` with modulus `κ` if and only if `F` is linearly open around `(x₀, y₀)` with rate
`1 / κ`. -/
@[main_result, cite mordukhovich2006
  "Theorem 1.57, Equivalence of metric regularity and linear openness"]
theorem has_metric_regularity_iff_linear_openness
    {F : X → Set Y} {x₀ : X} {y₀ : Y} {κ : ℝ} (hκ : 0 < κ) :
    HasMetricRegularityAt F x₀ y₀ κ ↔ HasLinearOpennessAt F x₀ y₀ κ := by
  constructor
  · rintro ⟨_, δx, hδx, δy, hδy, hreg⟩
    refine ⟨hκ, δx, hδx, δy, hδy, fun x hx y' hy' r hr y ⟨hy, hyr⟩ ↦ ?_⟩
    obtain ⟨hne, hdist⟩ := hreg x hx y hy y' hy'
    have hlt : infDist x (setInv F y) < r :=
      lt_of_le_of_lt hdist ((lt_div_iff₀' hκ).mp (mem_ball.mp hyr))
    obtain ⟨x', hx'F, hx'd⟩ := (infDist_lt_iff hne).mp hlt
    exact mem_iUnion₂.mpr ⟨x', mem_ball.mpr (by simpa [dist_comm] using hx'd), hx'F⟩
  · rintro ⟨_, δx, hδx, δy, hδy, hopen⟩
    refine ⟨hκ.le, δx, hδx, δy, hδy, fun x hx y hy y' hy' ↦ ?_⟩
    have hne : (setInv F y).Nonempty := by
      let r : ℝ := κ * dist y y' + 1
      have hr : 0 < r := by positivity
      have hyr : y ∈ ball y' (r / κ) := by
        rw [mem_ball, lt_div_iff₀' hκ]; linarith
      obtain ⟨x', _, hx'F⟩ := mem_iUnion₂.mp (hopen x hx y' hy' r hr ⟨hy, hyr⟩)
      exact ⟨x', hx'F⟩
    refine ⟨hne, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    let r : ℝ := κ * dist y y' + ε
    have hr : 0 < r := by positivity
    have hyr : y ∈ ball y' (r / κ) := by
      rw [mem_ball, lt_div_iff₀' hκ]; linarith
    obtain ⟨x', hx'b, hx'F⟩ := mem_iUnion₂.mp (hopen x hx y' hy' r hr ⟨hy, hyr⟩)
    have hle : infDist x (setInv F y) ≤ dist x x' := infDist_le_dist_of_mem hx'F
    have hlt : dist x x' < r := by simpa [mem_ball, dist_comm] using hx'b
    linarith

/-- Perturbed set-valued map `(F + g)(x) := {y + g x | y ∈ F x}`. -/
def addSingleValued {X Y : Type*} [Add Y] (F : X → Set Y) (g : X → Y) (x : X) : Set Y :=
  (fun y ↦ y + g x) '' F x

/-- **Strong metric subregularity stability under calm perturbations** ([mordukhovich2006]).
If `F` is strongly metrically subregular at `(x₀, y₀)` with modulus `κ` (i.e., `dist x x₀ ≤
κ * dist y₀ y'` for `y' ∈ F x` near `x₀`) and `g` is calm at `x₀` with modulus `L` satisfying
`κ * L < 1`, then `F + g` is strongly metrically subregular at `(x₀, y₀ + g x₀)` with sharp
modulus `κ / (1 - κ * L)`, and hence satisfies `HasMetricSubregularityAt`. -/
@[main_result, cite mordukhovich2006
  "Chapter 1, Stability of strong metric subregularity under calm perturbations"]
theorem strong_subregularity_stability_calm
    {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    {F : X → Set Y} {g : X → Y} {x₀ : X} {y₀ : Y} {κ L : ℝ}
    (hκ : 0 ≤ κ) (_hL : 0 ≤ L) (hκL : κ * L < 1)
    (hy₀ : y₀ ∈ F x₀)
    (hsub : ∃ δ > 0, ∀ x ∈ ball x₀ δ, ∀ y' ∈ F x, dist x x₀ ≤ κ * dist y₀ y')
    (hg : ∃ δg > 0, ∀ x ∈ ball x₀ δg, ‖g x - g x₀‖ ≤ L * dist x x₀) :
    (∃ δ' > 0, ∀ x ∈ ball x₀ δ', ∀ z' ∈ addSingleValued F g x,
        dist x x₀ ≤ (κ / (1 - κ * L)) * dist (y₀ + g x₀) z') ∧
      HasMetricSubregularityAt (addSingleValued F g) x₀ (y₀ + g x₀) (κ / (1 - κ * L)) := by
  obtain ⟨δ, hδ, hsub⟩ := hsub
  obtain ⟨δg, hδg, hg⟩ := hg
  have hden : 0 < 1 - κ * L := sub_pos.mpr hκL
  have hstrong : ∀ x ∈ ball x₀ (min δ δg), ∀ z' ∈ addSingleValued F g x,
      dist x x₀ ≤ (κ / (1 - κ * L)) * dist (y₀ + g x₀) z' := by
    rintro x hx z' ⟨y', hy'F, rfl⟩
    have hx1 : x ∈ ball x₀ δ := ball_subset_ball (min_le_left _ _) hx
    have hx2 : x ∈ ball x₀ δg := ball_subset_ball (min_le_right _ _) hx
    have h1 : dist x x₀ ≤ κ * dist y₀ y' := hsub x hx1 y' hy'F
    have h2 : dist y₀ y' ≤ dist (y₀ + g x₀) (y' + g x) + ‖g x - g x₀‖ := by
      have : y₀ - y' = (y₀ + g x₀ - (y' + g x)) + (g x - g x₀) := by abel
      rw [dist_eq_norm, dist_eq_norm, this]
      exact norm_add_le _ _
    have h3 : ‖g x - g x₀‖ ≤ L * dist x x₀ := hg x hx2
    have h4 : (1 - κ * L) * dist x x₀ ≤ κ * dist (y₀ + g x₀) (y' + g x) := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    linarith
  refine ⟨⟨min δ δg, lt_min hδ hδg, hstrong⟩,
    ⟨div_nonneg hκ hden.le, min δ δg, lt_min hδ hδg, fun x hx z' hz' ↦ ?_⟩⟩
  have hx₀_mem : x₀ ∈ setInv (addSingleValued F g) (y₀ + g x₀) := ⟨y₀, hy₀, rfl⟩
  exact (infDist_le_dist_of_mem hx₀_mem).trans (hstrong x hx z' hz')

end GraphAndOpenness

section LyusternikGraves

/-- **Uniform Lyusternik–Graves theorem**: the regularity radii `(r₀, r₀)` depend only on
`(κ, L, R, δx, δy, δg)` and not on the specific `L`-Lipschitz perturbation `g`. -/
lemma lyusternik_graves_uniform_radii
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [NormedAddCommGroup Y]
    {F : X → Set Y} {x₀ : X} {y₀ : Y} {κ L R δx δy δg : ℝ}
    (hκ : 0 < κ) (hL : 0 ≤ L) (hκL : κ * L < 1) (hy₀ : y₀ ∈ F x₀)
    (hR : 0 < R) (hcl : IsClosed (setGraph F ∩ closedBall (x₀, y₀) R))
    (hδx : 0 < δx) (hδy : 0 < δy) (hδg : 0 < δg)
    (hFreg : ∀ x ∈ ball x₀ δx, ∀ y ∈ ball y₀ δy, ∀ y' ∈ F x,
      (setInv F y).Nonempty ∧ infDist x (setInv F y) ≤ κ * dist y y') :
    ∃ r₀ > 0, ∀ g : X → Y,
      (∀ x₁ ∈ ball x₀ δg, ∀ x₂ ∈ ball x₀ δg, ‖g x₁ - g x₂‖ ≤ L * dist x₁ x₂) →
      ∀ x₁ ∈ ball x₀ r₀, ∀ w ∈ ball (y₀ + g x₀) r₀, ∀ z₁ ∈ addSingleValued F g x₁,
        (setInv (addSingleValued F g) w).Nonempty ∧
        infDist x₁ (setInv (addSingleValued F g) w) ≤ (κ / (1 - κ * L)) * dist w z₁ := by
  have hden : 0 < 1 - κ * L := sub_pos.mpr hκL
  have hκ' : 0 < κ / (1 - κ * L) := div_pos hκ hden
  let ρ : ℝ := min (min δx δg) (min δy R)
  have hρ : 0 < ρ := lt_min (lt_min hδx hδg) (lt_min hδy hR)
  have hρ_x : ρ ≤ δx := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_g : ρ ≤ δg := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_y : ρ ≤ δy := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_R : ρ ≤ R := (min_le_right _ _).trans (min_le_right _ _)
  let c : ℝ := κ / (1 - κ * L)
  let r₁ : ℝ := min ρ (ρ / (2 * (L + 1)))
  have hr₁ : 0 < r₁ := lt_min hρ (by positivity)
  have hr₁_ρ : r₁ ≤ ρ := min_le_left _ _
  have hL_r₁ : L * r₁ ≤ ρ / 2 := by
    have h1 : r₁ ≤ ρ / (2 * (L + 1)) := min_le_right _ _
    have h2 : (L + 1) * r₁ ≤ ρ / 2 := by
      calc (L + 1) * r₁ ≤ (L + 1) * (ρ / (2 * (L + 1))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ρ / 2 := by field_simp
    nlinarith
  let r₀ : ℝ := r₁ / (8 * (1 + c))
  have hr₀ : 0 < r₀ := by positivity
  have hr₀_r₁ : r₀ ≤ r₁ / 8 := by
    dsimp only [r₀]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hr₀_ρ : r₀ ≤ ρ / 4 := hr₀_r₁.trans (by linarith)
  refine ⟨r₀, hr₀, fun g hg_lip x₁ hx₁ w hw z₁ hz₁ ↦ ?_⟩
  have h_w_ball : ∀ w' ∈ ball (y₀ + g x₀) r₀, ∀ x ∈ ball x₀ r₁, w' - g x ∈ ball y₀ ρ := by
    intro w' hw' x hx
    rw [mem_ball]
    have h1 : dist (w' - g x) y₀ ≤ dist w' (y₀ + g x₀) + ‖g x - g x₀‖ := by
      have heq : (w' - g x) - y₀ = (w' - (y₀ + g x₀)) - (g x - g x₀) := by abel
      rw [dist_eq_norm, dist_eq_norm, heq]; exact norm_sub_le _ _
    have h2 : ‖g x - g x₀‖ ≤ L * dist x x₀ :=
      hg_lip x (ball_subset_ball (hr₁_ρ.trans hρ_g) hx) x₀ (mem_ball_self hδg)
    have h3 : L * dist x x₀ ≤ L * r₁ := mul_le_mul_of_nonneg_left (mem_ball.mp hx).le hL
    linarith [mem_ball.mp hw']
  have h_iter : ∀ σ : ℝ, κ < σ → σ * L < 1 →
      ∀ (u₀ : X) (y_init : Y),
        y_init ∈ F u₀ → dist u₀ x₀ < r₁ / 2 →
        (σ / (1 - σ * L)) * dist (w - g u₀) y_init < r₁ / 2 →
        ∃ u_star ∈ setInv (addSingleValued F g) w,
          dist u₀ u_star ≤ (σ / (1 - σ * L)) * dist (w - g u₀) y_init := by
    intro σ hσ_gt hσL u₀ y_init hy_init hu₀ hsmall
    by_cases heq : w - g u₀ = y_init
    · refine ⟨u₀, ⟨y_init, hy_init, by rw [← heq]; abel⟩, ?_⟩
      rw [heq, dist_self, dist_self, mul_zero]
    have hσ : 0 < σ := hκ.trans hσ_gt
    let q : ℝ := σ * L
    have hq_nn : 0 ≤ q := mul_nonneg hσ.le hL
    have hden' : 0 < 1 - q := sub_pos.mpr hσL
    let ε : ℝ := dist (w - g u₀) y_init
    have hε : 0 < ε := dist_pos.mpr heq
    have h_step : ∀ u ∈ ball x₀ r₁, ∀ y' ∈ F u, ∀ d : ℝ, 0 < d →
        dist (w - g u) y' ≤ d → ∃ u' ∈ setInv F (w - g u), dist u u' ≤ σ * d := by
      intro u hu y' hy' d hd hdist
      obtain ⟨hne, hinf⟩ := hFreg u (ball_subset_ball (hr₁_ρ.trans hρ_x) hu)
        (w - g u) (ball_subset_ball hρ_y (h_w_ball w hw u hu)) y' hy'
      have hlt : infDist u (setInv F (w - g u)) < σ * d := by
        have h1 : κ * dist (w - g u) y' ≤ κ * d := mul_le_mul_of_nonneg_left hdist hκ.le
        have h2 : κ * d < σ * d := mul_lt_mul_of_pos_right hσ_gt hd
        linarith
      obtain ⟨u', hu', hdu'⟩ := (infDist_lt_iff hne).mp hlt
      exact ⟨u', hu', hdu'.le⟩
    have h_u1 : ∃ u₁ ∈ setInv F (w - g u₀), dist u₀ u₁ ≤ σ * ε :=
      h_step u₀ (mem_ball.mpr (by linarith)) y_init hy_init ε hε le_rfl
    have h_geom : ∀ k : ℕ, σ * ε * (∑ i ∈ Finset.range (k + 1), q ^ i) ≤
        (σ / (1 - q)) * ε := fun k ↦ by
      have hsum : ∑ i ∈ Finset.range (k + 1), q ^ i ≤ 1 / (1 - q) :=
        ((summable_geometric_of_lt_one hq_nn hσL).sum_le_tsum _
          fun _ _ ↦ pow_nonneg hq_nn _).trans_eq
          (by rw [tsum_geometric_of_lt_one hq_nn hσL, one_div])
      calc σ * ε * ∑ i ∈ Finset.range (k + 1), q ^ i
          ≤ σ * ε * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (σ / (1 - q)) * ε := by ring
    let St (k : ℕ) := {p : X × X //
      dist p.1 x₀ < r₁ ∧ dist p.2 x₀ < r₁ ∧ (w - g p.1) ∈ F p.2 ∧
      dist p.1 p.2 ≤ σ * ε * q ^ k ∧
      dist u₀ p.2 ≤ σ * ε * ∑ i ∈ Finset.range (k + 1), q ^ i}
    have h_base : Nonempty (St 0) := by
      obtain ⟨u₁, hu₁, hd₁⟩ := h_u1
      refine ⟨⟨(u₀, u₁), by linarith, ?_, hu₁, by simpa using hd₁, by simpa using hd₁⟩⟩
      have htri : dist u₁ x₀ ≤ dist u₁ u₀ + dist u₀ x₀ := dist_triangle _ _ _
      have h1 : σ * ε ≤ (σ / (1 - q)) * ε := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hden']
        have : 0 ≤ σ * ε * q := mul_nonneg (mul_nonneg hσ.le hε.le) hq_nn
        linarith
      have hsmall' : σ * ε < r₁ / 2 := lt_of_le_of_lt h1 hsmall
      calc dist u₁ x₀ ≤ dist u₁ u₀ + dist u₀ x₀ := htri
        _ = dist u₀ u₁ + dist u₀ x₀ := by rw [dist_comm u₁ u₀]
        _ ≤ σ * ε + dist u₀ x₀ := add_le_add hd₁ le_rfl
        _ < r₁ / 2 + r₁ / 2 := add_lt_add hsmall' (mem_ball.mp hu₀)
        _ = r₁ := add_halves r₁
    let h_next : ∀ k : ℕ, St k → St (k + 1) := fun k s ↦ by
      let up := s.1.1
      let uc := s.1.2
      have hup_b : dist up x₀ < r₁ := s.2.1
      have huc_b : dist uc x₀ < r₁ := s.2.2.1
      have huc_F : w - g up ∈ F uc := s.2.2.2.1
      have hd_step : dist up uc ≤ σ * ε * q ^ k := s.2.2.2.2.1
      have hd_tot : dist u₀ uc ≤ σ * ε * ∑ i ∈ Finset.range (k + 1), q ^ i := s.2.2.2.2.2
      have h_res : dist (w - g uc) (w - g up) ≤ L * (σ * ε * q ^ k) := by
        have : (w - g uc) - (w - g up) = -(g uc - g up) := by abel
        rw [dist_eq_norm, this, norm_neg]
        have hlip := hg_lip uc (ball_subset_ball (hr₁_ρ.trans hρ_g) (mem_ball.mpr huc_b))
          up (ball_subset_ball (hr₁_ρ.trans hρ_g) (mem_ball.mpr hup_b))
        exact hlip.trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) hL)
      have h_ex : ∃ u' ∈ setInv F (w - g uc), dist uc u' ≤ σ * ε * q ^ (k + 1) := by
        by_cases hL0 : L = 0
        · have heq' : w - g uc = w - g up := by
            have h0 : dist (w - g uc) (w - g up) ≤ 0 := by simpa [hL0] using h_res
            exact dist_eq_zero.mp (le_antisymm h0 dist_nonneg)
          refine ⟨uc, by change w - g uc ∈ F uc; rwa [heq'], ?_⟩
          rw [dist_self]; positivity
        · have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
          obtain ⟨u', hu', hdu'⟩ := h_step uc (mem_ball.mpr huc_b) (w - g up) huc_F
            (L * (σ * ε * q ^ k)) (by positivity) h_res
          exact ⟨u', hu', hdu'.trans_eq (by dsimp only [q]; ring)⟩
      let u' := Classical.choose h_ex
      have hu'_spec := Classical.choose_spec h_ex
      have h_tot' : dist u₀ u' ≤ σ * ε * ∑ i ∈ Finset.range (k + 2), q ^ i := by
        rw [Finset.sum_range_succ, mul_add]
        exact (dist_triangle u₀ uc u').trans (add_le_add hd_tot hu'_spec.2)
      have hu'_b : dist u' x₀ < r₁ := by
        have htri := dist_triangle u' u₀ x₀
        rw [dist_comm u' u₀] at htri; linarith [h_geom (k + 1)]
      exact ⟨(uc, u'), huc_b, hu'_b, hu'_spec.1, hu'_spec.2, h_tot'⟩
    let st : ∀ k, St k := Nat.rec (Classical.choice h_base) h_next
    let u : ℕ → X := fun k ↦ (st k).1.2
    have h_prev_eq : ∀ k, (st (k + 1)).1.1 = u k := fun _ ↦ rfl
    have h_cau : CauchySeq u :=
      cauchySeq_of_le_geometric q (σ * ε * q) hσL (fun k ↦ by
        have hstep := (st (k + 1)).2.2.2.2.1
        rw [h_prev_eq k] at hstep
        exact hstep.trans_eq (by rw [pow_succ']; ring))
    obtain ⟨u_star, hu_lim⟩ := cauchySeq_tendsto_of_complete h_cau
    have hu_dist : dist u₀ u_star ≤ (σ / (1 - q)) * ε :=
      le_of_tendsto (tendsto_const_nhds.dist hu_lim)
        (Eventually.of_forall fun k ↦ (st k).2.2.2.2.2.trans (h_geom k))
    have hg_lim : Tendsto (fun k ↦ w - g (st k).1.1) atTop (𝓝 (w - g u_star)) := by
      have h_prev_lim : Tendsto (fun k ↦ (st k).1.1) atTop (𝓝 u_star) := by
        rw [tendsto_iff_dist_tendsto_zero]
        exact (tendsto_iff_dist_tendsto_zero.mp hu_lim).comp (tendsto_sub_atTop_nat 1)
          |>.congr' (by filter_upwards [eventually_ge_atTop 1] with k hk
                        cases k with
                        | zero => omega
                        | succ k =>
                          change dist (u k) u_star = dist (st (k + 1)).1.1 u_star
                          rw [h_prev_eq k])
      have h_gx : Tendsto (fun k ↦ g (st k).1.1) atTop (𝓝 (g u_star)) := by
        rw [Metric.tendsto_atTop]; intro γ hγ
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_prev_lim (γ / (L + 1)) (by positivity)
        refine ⟨N, fun k hk ↦ ?_⟩
        rw [dist_eq_norm]
        have hu_star_g : u_star ∈ ball x₀ δg := by
          rw [mem_ball]
          have htri := dist_triangle u_star u₀ x₀
          rw [dist_comm u_star u₀] at htri
          exact lt_of_lt_of_le (by linarith) (hr₁_ρ.trans hρ_g)
        have h1 := hg_lip (st k).1.1
          (ball_subset_ball (hr₁_ρ.trans hρ_g) (mem_ball.mpr (st k).2.1)) u_star hu_star_g
        calc ‖g (st k).1.1 - g u_star‖ ≤ L * dist (st k).1.1 u_star := h1
          _ ≤ (L + 1) * dist (st k).1.1 u_star := by
              nlinarith [dist_nonneg (x := (st k).1.1) (y := u_star)]
          _ < (L + 1) * (γ / (L + 1)) := mul_lt_mul_of_pos_left (hN k hk) (by positivity)
          _ = γ := by field_simp
      exact tendsto_const_nhds.sub h_gx
    have h_pair_mem : ∀ k, (u k, w - g (st k).1.1) ∈ setGraph F ∩ closedBall (x₀, y₀) R :=
      fun k ↦ ⟨(st k).2.2.2.1, by
        rw [mem_closedBall, Prod.dist_eq]
        exact max_le ((st k).2.2.1.le.trans (hr₁_ρ.trans hρ_R))
          ((h_w_ball w hw _ (mem_ball.mpr (st k).2.1)).le.trans hρ_R)⟩
    have h_in_F : w - g u_star ∈ F u_star :=
      (hcl.mem_of_tendsto (hu_lim.prodMk_nhds hg_lim) (Eventually.of_forall h_pair_mem)).1
    exact ⟨u_star, ⟨w - g u_star, h_in_F, by abel⟩, hu_dist⟩
  obtain ⟨y₁, hy₁F, rfl⟩ := hz₁
  have h_ne_and_le : ∀ σ : ℝ, κ < σ → σ * L < 1 → σ / (1 - σ * L) ≤ 2 * c →
      (setInv (addSingleValued F g) w).Nonempty ∧
      infDist x₁ (setInv (addSingleValued F g) w) ≤
        (σ / (1 - σ * L)) * dist w (y₁ + g x₁) := by
    intro σ hσ_gt hσL hσ_2c
    have hσ : 0 < σ := hκ.trans hσ_gt
    have hden' : 0 < 1 - σ * L := sub_pos.mpr hσL
    have hres_eq : dist (w - g x₁) y₁ = dist w (y₁ + g x₁) := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    by_cases hA : (σ / (1 - σ * L)) * dist (w - g x₁) y₁ < r₁ / 2
    · obtain ⟨u_star, hu_star, hdu⟩ := h_iter σ hσ_gt hσL x₁ y₁ hy₁F
        ((mem_ball.mp hx₁).trans_le (hr₀_r₁.trans (by linarith))) hA
      exact ⟨⟨u_star, hu_star⟩, (infDist_le_dist_of_mem hu_star).trans (by rwa [hres_eq] at hdu)⟩
    · have hB_eq : dist (w - g x₀) y₀ = dist w (y₀ + g x₀) := by
        rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
      have hB_quarter : (σ / (1 - σ * L)) * dist (w - g x₀) y₀ < r₁ / 4 := by
        have hw_lt : dist (w - g x₀) y₀ < r₀ := by rwa [hB_eq, ← mem_ball]
        have h1 : (σ / (1 - σ * L)) * dist (w - g x₀) y₀ ≤ 2 * c * r₀ :=
          mul_le_mul hσ_2c hw_lt.le dist_nonneg (by positivity)
        have h2 : 2 * c * r₀ < r₁ / 4 := by
          dsimp only [r₀]
          have heq' : 2 * c * (r₁ / (8 * (1 + c))) = r₁ / 4 * (c / (1 + c)) := by field_simp; ring
          rw [heq']
          have : c / (1 + c) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          nlinarith
        linarith
      obtain ⟨u_star, hu_star, hdu⟩ := h_iter σ hσ_gt hσL x₀ y₀ hy₀
        (by rw [dist_self]; positivity) (by linarith : _ < r₁ / 2)
      refine ⟨⟨u_star, hu_star⟩, (infDist_le_dist_of_mem hu_star).trans ?_⟩
      have htri : dist x₁ u_star ≤ dist x₁ x₀ + dist x₀ u_star := dist_triangle _ _ _
      rw [← hres_eq]
      have hA_le : r₁ / 2 ≤ (σ / (1 - σ * L)) * dist (w - g x₁) y₁ := le_of_not_gt hA
      have hx1_lt : dist x₁ x₀ < r₀ := mem_ball.mp hx₁
      have hr0_le : r₀ ≤ r₁ / 4 := by
        dsimp only [r₀]
        have hc_nn : 0 ≤ c := hκ'.le
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
  have hcont : ContinuousAt (fun σ : ℝ ↦ σ / (1 - σ * L)) κ :=
    continuousAt_id.div (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) hden.ne'
  have hσ₀ : ∃ σ : ℝ, κ < σ ∧ σ * L < 1 ∧ σ / (1 - σ * L) ≤ 2 * c := by
    have h1 : ∀ᶠ σ : ℝ in 𝓝 κ, σ * L < 1 ∧ σ / (1 - σ * L) < 2 * c := by
      filter_upwards [(continuousAt_id.mul continuousAt_const).eventually (gt_mem_nhds hκL),
        hcont.eventually (gt_mem_nhds (by linarith : c < 2 * c))] with σ hσ1 hσ2
      exact ⟨hσ1, hσ2⟩
    obtain ⟨δ, hδ, hδ_bd⟩ := Metric.eventually_nhds_iff.mp h1
    refine ⟨κ + δ / 2, by linarith,
      (hδ_bd (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)).1,
      (hδ_bd (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)).2.le⟩
  obtain ⟨σ₀, hσ₀_gt, hσ₀L, hσ₀_2c⟩ := hσ₀
  refine ⟨(h_ne_and_le σ₀ hσ₀_gt hσ₀L hσ₀_2c).1, le_of_forall_pos_le_add fun η hη ↦ ?_⟩
  have hε_d : 0 < η / (dist w (y₁ + g x₁) + 1) := by positivity
  obtain ⟨δσ, hδσ, hδσ_bd⟩ := Metric.continuousAt_iff.mp hcont _ hε_d
  let σ : ℝ := min σ₀ (κ + δσ / 2)
  have hσ_gt : κ < σ := lt_min hσ₀_gt (by linarith)
  have hσL : σ * L < 1 := (mul_le_mul_of_nonneg_right (min_le_left _ _) hL).trans_lt hσ₀L
  have hσ_2c : σ / (1 - σ * L) ≤ 2 * c := by
    have hden' : 0 < 1 - σ * L := sub_pos.mpr hσL
    have hden0 : 0 < 1 - σ₀ * L := sub_pos.mpr hσ₀L
    have hle : σ / (1 - σ * L) ≤ σ₀ / (1 - σ₀ * L) := by
      rw [div_le_div_iff₀ hden' hden0]; nlinarith [min_le_left σ₀ (κ + δσ / 2)]
    exact hle.trans hσ₀_2c
  have hσ_close : σ / (1 - σ * L) ≤ c + η / (dist w (y₁ + g x₁) + 1) := by
    have hd : dist σ κ < δσ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hσ_gt)]
      linarith [min_le_right σ₀ (κ + δσ / 2)]
    linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hδσ_bd hd)).2]
  have h1 := (h_ne_and_le σ hσ_gt hσL hσ_2c).2
  have h2 : η / (dist w (y₁ + g x₁) + 1) * dist w (y₁ + g x₁) ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  linarith [mul_le_mul_of_nonneg_right hσ_close (dist_nonneg (x := w) (y := y₁ + g x₁))]

/-- **Lyusternik–Graves theorem for set-valued maps** ([mordukhovich2006]).
Let `X` be a complete metric space, `Y` a real normed space, and `F : X → Set Y` a set-valued map
whose graph is closed in a closed ball around `(x₀, y₀)` with `y₀ ∈ F x₀`. If `F` is metrically
regular at `(x₀, y₀)` with modulus `κ > 0` and `g : X → Y` is `L`-Lipschitz near `x₀` with
`κ * L < 1`, then the perturbed map `F + g` is metrically regular at `(x₀, y₀ + g x₀)` with the
sharp modulus `κ / (1 - κ * L)`. -/
@[main_result, cite mordukhovich2006
  "Theorem 1.59, Extended Lyusternik–Graves stability of metric regularity"]
theorem lyusternik_graves_metric_regularity
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [NormedAddCommGroup Y]
    {F : X → Set Y} {g : X → Y} {x₀ : X} {y₀ : Y} {κ L : ℝ}
    (hκ : 0 < κ) (hL : 0 ≤ L) (hκL : κ * L < 1) (hy₀ : y₀ ∈ F x₀)
    (hclosed : ∃ R > 0, IsClosed (setGraph F ∩ closedBall (x₀, y₀) R))
    (hreg : HasMetricRegularityAt F x₀ y₀ κ)
    (hg : ∃ δg > 0, ∀ x₁ ∈ ball x₀ δg, ∀ x₂ ∈ ball x₀ δg, ‖g x₁ - g x₂‖ ≤ L * dist x₁ x₂) :
    HasMetricRegularityAt (addSingleValued F g) x₀ (y₀ + g x₀) (κ / (1 - κ * L)) := by
  obtain ⟨R, hR, hcl⟩ := hclosed
  obtain ⟨_, δx, hδx, δy, hδy, hFreg⟩ := hreg
  obtain ⟨δg, hδg, hg_lip⟩ := hg
  obtain ⟨r₀, hr₀, hunif⟩ :=
    lyusternik_graves_uniform_radii hκ hL hκL hy₀ hR hcl hδx hδy hδg hFreg
  exact ⟨div_nonneg hκ.le (sub_pos.mpr hκL).le, r₀, hr₀, r₀, hr₀, hunif g hg_lip⟩

end LyusternikGraves

section Coderivatives

variable {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Fréchet coderivative `D̂*F(x, y)(y*) := {x* | (x*, -y*) ∈ N̂(gph F; (x, y))}`. -/
def frechetCoderivative (F : E → Set Y) (x : E) (y : Y)
    (yStar : StrongDual ℝ Y) : Set (StrongDual ℝ E) :=
  {xStar : StrongDual ℝ E | xStar.coprod (-yStar) ∈ frechetNormalCone (setGraph F) (x, y)}

/-- Norm-limiting (Mordukhovich) coderivative
`D*F(x, y)(y*) := {x* | (x*, -y*) ∈ N(gph F; (x, y))}`. -/
def limitingCoderivative (F : E → Set Y) (x : E) (y : Y)
    (yStar : StrongDual ℝ Y) : Set (StrongDual ℝ E) :=
  {xStar : StrongDual ℝ E | xStar.coprod (-yStar) ∈ limitingNormalCone (setGraph F) (x, y)}

/-- Helper: Fréchet normal bound under metric regularity at a single point `(x, y) ∈ gph F`. -/
private lemma norm_le_of_mem_frechetCoderivative_of_reg
    {F : E → Set Y} {x : E} {y : Y} {κ : ℝ} (hκ : 0 < κ)
    (hreg_pt : ∃ δy > 0, ∀ w ∈ ball y δy,
      (setInv F w).Nonempty ∧ infDist x (setInv F w) ≤ κ * dist w y)
    {yStar : StrongDual ℝ Y} {xStar : StrongDual ℝ E}
    (hxStar : xStar ∈ frechetCoderivative F x y yStar) :
    ‖yStar‖ ≤ κ * ‖xStar‖ := by
  obtain ⟨δy, hδy, hreg⟩ := hreg_pt
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h_dir : ∀ z : Y, z ≠ 0 → yStar z ≤ κ * ‖xStar‖ * ‖z‖ := fun z hz ↦ by
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have h_bound : ∀ ε > 0, ∀ s > 0,
        yStar z ≤ (κ + ε) * ‖xStar‖ * ‖z‖ + s * (κ + ε + 1) * ‖z‖ := by
      intro ε hε s hs
      obtain ⟨r, hr_pos, hr⟩ := (mem_frechetNormalCone_iff_exists_pos.mp hxStar).2 s hs
      let t : ℝ := min (δy / (2 * ‖z‖)) (r / (2 * (κ + ε + 1) * ‖z‖))
      have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
      let w : Y := y - t • z
      have hw_dist : dist w y = t * ‖z‖ := by
        rw [dist_eq_norm, show w - y = -(t • z) by simp [w], norm_neg, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
      have hw_ball : w ∈ ball y δy := by
        rw [mem_ball, hw_dist]
        have : t * ‖z‖ ≤ δy / 2 := by
          calc t * ‖z‖ ≤ δy / (2 * ‖z‖) * ‖z‖ :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) hz_pos.le
            _ = δy / 2 := by field_simp
        linarith
      obtain ⟨hne, hinf⟩ := hreg w hw_ball
      have hlt : infDist x (setInv F w) < (κ + ε) * t * ‖z‖ := by
        rw [hw_dist] at hinf; linarith [show 0 < ε * t * ‖z‖ by positivity]
      obtain ⟨x', hx'F, hx'd⟩ := (infDist_lt_iff hne).mp hlt
      have hx'_norm : ‖x' - x‖ ≤ (κ + ε) * t * ‖z‖ := by
        have := hx'd.le; rwa [dist_comm, dist_eq_norm] at this
      have hp_norm : ‖(x', w) - (x, y)‖ ≤ (κ + ε + 1) * t * ‖z‖ := by
        have htz_nn : 0 ≤ t * ‖z‖ := by positivity
        change max ‖x' - x‖ ‖w - y‖ ≤ (κ + ε + 1) * t * ‖z‖
        refine max_le (hx'_norm.trans (by
          rw [show (κ + ε + 1) * t * ‖z‖ = (κ + ε) * t * ‖z‖ + t * ‖z‖ by ring]; linarith)) ?_
        rw [show w - y = -(t • z) by simp [w], norm_neg, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        have hke_nn : 0 ≤ (κ + ε) * (t * ‖z‖) := by positivity
        rw [show (κ + ε + 1) * t * ‖z‖ = (κ + ε) * (t * ‖z‖) + t * ‖z‖ by ring]; linarith
      have hp_ball : ‖(x', w) - (x, y)‖ < r := by
        have : t * ‖z‖ ≤ r / (2 * (κ + ε + 1)) := by
          calc t * ‖z‖ ≤ r / (2 * (κ + ε + 1) * ‖z‖) * ‖z‖ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hz_pos.le
            _ = r / (2 * (κ + ε + 1)) := by field_simp
        have hpos : 0 < κ + ε + 1 := by positivity
        have h2 : (κ + ε + 1) * (t * ‖z‖) ≤ r / 2 := by
          calc (κ + ε + 1) * (t * ‖z‖) ≤ (κ + ε + 1) * (r / (2 * (κ + ε + 1))) :=
                mul_le_mul_of_nonneg_left this hpos.le
            _ = r / 2 := by field_simp
        have hp' : ‖(x', w) - (x, y)‖ ≤ (κ + ε + 1) * (t * ‖z‖) := by
          simpa [mul_assoc] using hp_norm
        exact (hp'.trans h2).trans_lt (half_lt_self hr_pos)
      have hineq : xStar (x' - x) - yStar (w - y) ≤ s * ‖(x', w) - (x, y)‖ := by
        have := hr (x', w) hx'F hp_ball
        simpa [ContinuousLinearMap.coprod_apply, sub_eq_add_neg] using this
      have hwy : -(yStar (w - y)) = t * yStar z := by
        rw [show w - y = -(t • z) by simp [w], map_neg, neg_neg, map_smul, smul_eq_mul]
      have hx_neg : -(xStar (x' - x)) ≤ ‖xStar‖ * ‖x' - x‖ := by
        have := ContinuousLinearMap.le_opNorm xStar (x' - x)
        exact (neg_le_abs _).trans this
      have h1 : ‖xStar‖ * ‖x' - x‖ ≤ ‖xStar‖ * ((κ + ε) * t * ‖z‖) :=
        mul_le_mul_of_nonneg_left hx'_norm (norm_nonneg _)
      have h2 : s * ‖(x', w) - (x, y)‖ ≤ s * ((κ + ε + 1) * t * ‖z‖) :=
        mul_le_mul_of_nonneg_left hp_norm hs.le
      have htot' : t * yStar z ≤ t * ((κ + ε) * ‖xStar‖ * ‖z‖ + s * (κ + ε + 1) * ‖z‖) := by
        linarith [hineq, hwy, hx_neg, h1, h2]
      exact le_of_mul_le_mul_left htot' ht_pos
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let ε : ℝ := η / (2 * (‖xStar‖ + 1) * ‖z‖)
    let s : ℝ := η / (2 * (κ + ε + 1) * ‖z‖)
    have h1 := h_bound ε (by positivity) s (by positivity)
    have h2 : ε * ‖xStar‖ * ‖z‖ ≤ η / 2 := by
      have hstep : ε * ‖xStar‖ ≤ ε * (‖xStar‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc ε * ‖xStar‖ * ‖z‖ ≤ ε * (‖xStar‖ + 1) * ‖z‖ :=
            mul_le_mul_of_nonneg_right hstep hz_pos.le
        _ = η / 2 := by
          have hne : ‖xStar‖ + 1 ≠ 0 := by positivity
          dsimp only [ε]; field_simp [hne, hz_pos.ne']
    have h3 : s * (κ + ε + 1) * ‖z‖ = η / 2 := by
      have hne : κ + ε + 1 ≠ 0 := by positivity
      dsimp only [s]; field_simp [hne, hz_pos.ne']
    linarith
  refine abs_le.mpr ⟨?_, h_dir v hv⟩
  have := h_dir (-v) (neg_ne_zero.mpr hv)
  rw [map_neg, norm_neg] at this
  linarith

/-- **Mordukhovich coderivative necessary condition for metric regularity** ([mordukhovich2006]).
On arbitrary real normed spaces `E, Y` (without finite-dimensionality or completeness), if `F` is
metrically regular at `(x₀, y₀)` with modulus `κ > 0`, then:
1. every `x* ∈ frechetCoderivative F x₀ y₀ y*` satisfies `‖y*‖ ≤ κ * ‖x*‖`;
2. every `x* ∈ limitingCoderivative F x₀ y₀ y*` satisfies `‖y*‖ ≤ κ * ‖x*‖`;
3. in particular, `0 ∈ limitingCoderivative F x₀ y₀ y* → y* = 0`. -/
@[main_result, cite mordukhovich2006
  "Theorem 1.54, Coderivative necessary condition for metric regularity"]
theorem mordukhovich_coderivative_necessary
    {F : E → Set Y} {x₀ : E} {y₀ : Y} {κ : ℝ} (hκ : 0 < κ)
    (hreg : HasMetricRegularityAt F x₀ y₀ κ) :
    (∀ yStar xStar, xStar ∈ frechetCoderivative F x₀ y₀ yStar → ‖yStar‖ ≤ κ * ‖xStar‖) ∧
    (∀ yStar xStar, xStar ∈ limitingCoderivative F x₀ y₀ yStar → ‖yStar‖ ≤ κ * ‖xStar‖) ∧
    (∀ yStar, (0 : StrongDual ℝ E) ∈ limitingCoderivative F x₀ y₀ yStar → yStar = 0) := by
  obtain ⟨_, δx, hδx, δy, hδy, hFreg⟩ := hreg
  have hfr : ∀ yStar xStar, xStar ∈ frechetCoderivative F x₀ y₀ yStar → ‖yStar‖ ≤ κ * ‖xStar‖ :=
    fun yStar xStar hxStar ↦
      norm_le_of_mem_frechetCoderivative_of_reg hκ
        ⟨δy, hδy, fun w hw ↦ hFreg x₀ (mem_ball_self hδx) w hw y₀ hxStar.1⟩ hxStar
  have hlim : ∀ yStar xStar, xStar ∈ limitingCoderivative F x₀ y₀ yStar →
      ‖yStar‖ ≤ κ * ‖xStar‖ := by
    intro yStar xStar ⟨p, η, hη, hp_lim, hη_lim⟩
    have hp_ev : ∀ᶠ n in atTop, p n ∈ ball (x₀, y₀) (min δx δy) :=
      hp_lim.eventually (ball_mem_nhds _ (lt_min hδx hδy))
    have hη_bd : ∀ᶠ n in atTop,
        ‖-(η n).comp (ContinuousLinearMap.inr ℝ E Y)‖ ≤
          κ * ‖(η n).comp (ContinuousLinearMap.inl ℝ E Y)‖ := by
      filter_upwards [hp_ev] with n hn
      have hpn : (p n).1 ∈ ball x₀ δx ∧ (p n).2 ∈ ball y₀ δy := by
        rw [mem_ball, Prod.dist_eq, max_lt_iff] at hn
        exact ⟨mem_ball.mpr (hn.1.trans_le (min_le_left _ _)),
               mem_ball.mpr (hn.2.trans_le (min_le_right _ _))⟩
      have hδy' : 0 < δy - dist (p n).2 y₀ := sub_pos.mpr (mem_ball.mp hpn.2)
      let xS := (η n).comp (ContinuousLinearMap.inl ℝ E Y)
      let yS := -((η n).comp (ContinuousLinearMap.inr ℝ E Y))
      have hcop : xS.coprod (-yS) = η n :=
        ContinuousLinearMap.ext fun p ↦ by simp [xS, yS]
      have hxS : xS ∈ frechetCoderivative F (p n).1 (p n).2 yS := by
        change xS.coprod (-yS) ∈ frechetNormalCone (setGraph F) (p n)
        rw [hcop]; exact hη n
      exact norm_le_of_mem_frechetCoderivative_of_reg hκ
        ⟨δy - dist (p n).2 y₀, hδy', fun w hw ↦ by
          have hwb : w ∈ ball y₀ δy := by
            rw [mem_ball]; linarith [dist_triangle w (p n).2 y₀, mem_ball.mp hw]
          exact hFreg (p n).1 hpn.1 w hwb (p n).2 (hη n).1⟩ hxS
    have hlhs : Tendsto (fun n ↦ ‖-(η n).comp (ContinuousLinearMap.inr ℝ E Y)‖) atTop
        (𝓝 ‖yStar‖) := by
      have h_eq : -(xStar.coprod (-yStar)).comp (ContinuousLinearMap.inr ℝ E Y) = yStar := by
        ext v; simp
      rw [← h_eq]
      exact (((ContinuousLinearMap.compL ℝ Y (E × Y) ℝ).flip
        (ContinuousLinearMap.inr ℝ E Y)).continuous.neg.tendsto _ |>.comp hη_lim).norm
    have hrhs : Tendsto (fun n ↦ κ * ‖(η n).comp (ContinuousLinearMap.inl ℝ E Y)‖) atTop
        (𝓝 (κ * ‖xStar‖)) := by
      have h_eq : (xStar.coprod (-yStar)).comp (ContinuousLinearMap.inl ℝ E Y) = xStar := by
        ext u; simp
      rw [← h_eq]
      exact (((ContinuousLinearMap.compL ℝ E (E × Y) ℝ).flip
        (ContinuousLinearMap.inl ℝ E Y)).continuous.tendsto _ |>.comp hη_lim).norm.const_mul κ
    exact le_of_tendsto_of_tendsto hlhs hrhs hη_bd
  refine ⟨hfr, hlim, fun yStar h0 ↦ ?_⟩
  have := hlim yStar 0 h0
  simp only [norm_zero, mul_zero] at this
  exact norm_le_zero_iff.mp this

private lemma ekeland_coderivative_step
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    {F : E → Set Y} {x₀ x' : E} {y₀ y' w' : Y} {R : ℝ} {n : ℕ}
    (hR : 0 < R) (hcl : IsClosed (setGraph F ∩ closedBall (x₀, y₀) R))
    (hx' : x' ∈ ball x₀ (min (R / (8 * ((n : ℝ) + 17))) (1 / ((n : ℝ) + 17))))
    (hy' : y' ∈ ball y₀ (min (R / (8 * ((n : ℝ) + 17))) (1 / ((n : ℝ) + 17))))
    (hw' : w' ∈ ball y₀ (min (R / (8 * ((n : ℝ) + 17))) (1 / ((n : ℝ) + 17))))
    (hy'F : y' ∈ F x') (hpos' : 0 < dist w' y')
    (hno_sol : ∀ x'' ∈ ball x' (((n : ℝ) + 17) * dist w' y'), w' ∉ F x'') :
    ∃ (u : E) (v : Y) (xS : StrongDual ℝ E) (yS : StrongDual ℝ Y),
      (u, v) ∈ setGraph F ∧
      ‖u - x'‖ ≤ 3 / Real.sqrt ((n : ℝ) + 17) ∧
      ‖v - y'‖ ≤ 3 / Real.sqrt ((n : ℝ) + 17) ∧
      ‖xS‖ ≤ 2 / Real.sqrt ((n : ℝ) + 17) ∧
      ‖yS‖ ≥ 1 / 2 ∧ ‖yS‖ ≤ 2 ∧
      xS ∈ frechetCoderivative F u v yS := by
  let S : Set (E × Y) := setGraph F ∩ closedBall (x₀, y₀) R
  have : CompleteSpace S := hcl.isComplete.completeSpace_coe
  let N : ℝ := (n : ℝ) + 17
  have hn1 : 0 < N := by positivity
  have hsq_ge4 : 4 ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) hn1.le]
    dsimp only [N]; linarith
  let εn : ℝ := dist w' y'
  have hεn : 0 < εn := hpos'
  let α : ℝ := 1 / Real.sqrt N
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 4 := by
    dsimp only [α]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let lam : ℝ := Real.sqrt N * εn
  have hlam : 0 < lam := by positivity
  have hα_eq : εn / lam = α := by dsimp only [lam, α]; field_simp
  have hp0_mem : (x', y') ∈ S := ⟨hy'F, by
    rw [mem_closedBall, Prod.dist_eq]
    have hR8 : R / (8 * N) ≤ R := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ 8 * N := by dsimp only [N]; linarith
      nlinarith
    exact max_le (((mem_ball.mp hx').trans_le (min_le_left _ _)).le.trans hR8)
      (((mem_ball.mp hy').trans_le (min_le_left _ _)).le.trans hR8)⟩
  let ψ : S → ℝ := fun p ↦ ‖p.1.2 - w'‖
  have hψ_cont : Continuous ψ :=
    (continuous_snd.comp continuous_subtype_val).sub continuous_const |>.norm
  have hψ_p0 : ∀ p : S, ψ ⟨(x', y'), hp0_mem⟩ ≤ ψ p + εn := fun p ↦ by
    dsimp only [ψ]
    have : ‖y' - w'‖ = εn := by rw [← dist_eq_norm, dist_comm]
    rw [this]; linarith [norm_nonneg (p.1.2 - w')]
  obtain ⟨pStar, _, hp_dist, hp_min⟩ :=
    ODE.exists_ekeland_min hψ_cont (fun _ ↦ norm_nonneg _) hεn hlam hψ_p0
  let u := pStar.1.1
  let v := pStar.1.2
  have hvw_ne : v ≠ w' := by
    intro heq
    have h2 : dist u x' ≤ lam := (le_max_left _ _).trans hp_dist
    have h3 : lam < N * εn := by
      dsimp only [lam]
      have : Real.sqrt N < N := by
        rw [Real.sqrt_lt' hn1]; dsimp only [N]; nlinarith
      exact mul_lt_mul_of_pos_right this hεn
    exact hno_sol u (mem_ball.mpr (h2.trans_lt h3)) (heq ▸ pStar.2.1)
  have hvw_pos : 0 < ‖v - w'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvw_ne)
  have hlam_bd : lam ≤ 2 / Real.sqrt N := by
    have h_e : εn < 2 / N := by
      have h1 : dist w' y₀ < 1 / N := (mem_ball.mp hw').trans_le (min_le_right _ _)
      have h2 : dist y' y₀ < 1 / N := (mem_ball.mp hy').trans_le (min_le_right _ _)
      have htri := dist_triangle w' y₀ y'
      rw [dist_comm y₀ y'] at htri
      have hadd : 1 / N + 1 / N = 2 / N := by rw [← add_div]; norm_num
      linarith
    dsimp only [lam]
    have h3 : Real.sqrt N * (2 / N) = 2 / Real.sqrt N := by
      have hs_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hn1
      field_simp [hs_pos.ne', hn1.ne']
      rw [Real.sq_sqrt hn1.le]
    exact (mul_lt_mul_of_pos_left h_e (by positivity : 0 < Real.sqrt N)).le.trans_eq h3
  have hlam_R : lam ≤ R / 4 := by
    have h1 : dist w' y₀ < R / (8 * N) := (mem_ball.mp hw').trans_le (min_le_left _ _)
    have h2 : dist y' y₀ < R / (8 * N) := (mem_ball.mp hy').trans_le (min_le_left _ _)
    have h3 : εn < R / (4 * N) := by
      have := dist_triangle w' y₀ y'; rw [dist_comm y₀ y'] at this
      have hadd : R / (8 * N) + R / (8 * N) = R / (4 * N) := by ring
      linarith
    have hsq_le : Real.sqrt N ≤ N := by
      rw [Real.sqrt_le_left hn1.le]; dsimp only [N]; nlinarith
    calc lam = Real.sqrt N * εn := rfl
      _ ≤ N * (R / (4 * N)) := mul_le_mul hsq_le h3.le hεn.le hn1.le
      _ = R / 4 := by field_simp
  let φ₁ : E × Y → EReal := fun p ↦ ((‖p.2 - w'‖ + α * dist p (u, v) : ℝ) : EReal)
  let φ₂ : E × Y → EReal := Sᶜ.indicator fun _ ↦ (⊤ : EReal)
  have h0_mem : (0 : StrongDual ℝ (E × Y)) ∈ frechetSubdiff (fun p ↦ φ₁ p + φ₂ p) (u, v) := by
    have hval_uv : φ₂ (u, v) = 0 := indicator_of_notMem (notMem_compl_iff.mpr pStar.2) _
    rw [mem_frechetSubdiff_iff]
    refine ⟨by simp [φ₁, hval_uv], by simp [φ₁, hval_uv], ?_⟩
    intro s hs
    refine Filter.Eventually.of_forall fun p ↦ ?_
    by_cases hpS : p ∈ S
    · have hval_p : φ₂ p = 0 := indicator_of_notMem (notMem_compl_iff.mpr hpS) _
      simp only [φ₁, hval_p, hval_uv, add_zero, EReal.toReal_coe,
        zero_apply, dist_self, mul_zero, EReal.coe_le_coe_iff]
      have hm := hp_min ⟨p, hpS⟩
      rw [hα_eq] at hm
      have : 0 ≤ s * ‖p - (u, v)‖ := by positivity
      have hd_eq : dist (⟨p, hpS⟩ : S) pStar = dist p (u, v) := rfl
      rw [hd_eq] at hm; dsimp only [ψ] at hm; linarith
    · have hval_p : φ₂ p = ⊤ := indicator_of_mem (mem_compl hpS) _
      rw [hval_p, show φ₁ p + ⊤ = ⊤ from EReal.coe_add_top _]
      exact le_top
  have hφ₁_lsc : LowerSemicontinuous φ₁ :=
    (EReal.continuous_coe_iff.mpr ((continuous_snd.sub continuous_const).norm.add
      (continuous_const.mul (continuous_id.dist continuous_const)))).lowerSemicontinuous
  have hφ₂_lsc : LowerSemicontinuous φ₂ := by
    intro p y hy
    by_cases hpS : p ∈ S
    · have hp0 : φ₂ p = 0 := indicator_of_notMem (notMem_compl_iff.mpr hpS) _
      rw [hp0] at hy
      filter_upwards with q
      by_cases hqS : q ∈ S
      · rwa [show φ₂ q = 0 from indicator_of_notMem (notMem_compl_iff.mpr hqS) _]
      · rw [show φ₂ q = ⊤ from indicator_of_mem (mem_compl hqS) _]
        exact hy.trans_le le_top
    · filter_upwards [hcl.isOpen_compl.mem_nhds hpS] with q hq
      rw [show φ₂ q = ⊤ from indicator_of_mem hq _]
      exact hy.trans_le le_top
  let εf : ℝ := min α (min (R / 8) (min (‖v - w'‖ / 2) (1 / (2 * N))))
  have hεf : 0 < εf :=
    lt_min hα_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  obtain ⟨p₁, p₂, ξ₁, hξ₁, ξ₂, hξ₂, hp₁d, hp₂d, _, _, hsum_d⟩ :=
    frechetSubdiff_fuzzy_sum_finiteDimensional hφ₁_lsc hφ₂_lsc
      (fun _ ↦ EReal.coe_ne_bot _)
      (fun q ↦ by by_cases hq : q ∈ S <;> simp [φ₂, hq])
      h0_mem εf hεf
  have hεf_α : εf ≤ α := min_le_left _ _
  have hεf_R : εf ≤ R / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hεf_vw : εf ≤ ‖v - w'‖ / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεf_N : εf ≤ 1 / (2 * N) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let ξ₁x := ξ₁.comp (ContinuousLinearMap.inl ℝ E Y)
  let ξ₁y := ξ₁.comp (ContinuousLinearMap.inr ℝ E Y)
  have hξ₁x_bd : ‖ξ₁x‖ ≤ α := by
    refine ContinuousLinearMap.opNorm_le_bound _ hα_pos.le fun z ↦ ?_
    have hdir : ∀ w : E, ξ₁x w ≤ α * ‖w‖ := fun w ↦ by
      by_cases hw : w = 0
      · simp [hw]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      refine le_of_forall_pos_le_add fun s hs ↦ ?_
      have hfr := (mem_frechetSubdiff_iff.mp hξ₁).2.2 (s / ‖w‖) (by positivity)
      obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp hfr
      let t : ℝ := δ / (2 * ‖w‖)
      have ht : 0 < t := by positivity
      have hmem : (p₁.1 + t • w, p₁.2) ∈ ball p₁ δ := by
        rw [mem_ball, dist_eq_norm]
        change max ‖(p₁.1 + t • w) - p₁.1‖ ‖p₁.2 - p₁.2‖ < δ
        rw [sub_self, norm_zero, max_eq_left (norm_nonneg _), add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg ht.le]
        have : t * ‖w‖ = δ / 2 := by dsimp only [t]; field_simp
        linarith
      have hi := hδb hmem
      simp only [φ₁, EReal.toReal_coe, EReal.coe_le_coe_iff] at hi
      have hnd : dist (p₁.1 + t • w, p₁.2) (u, v) - dist p₁ (u, v) ≤ t * ‖w‖ := by
        have := dist_triangle (p₁.1 + t • w, p₁.2) p₁ (u, v)
        have hd' : dist (p₁.1 + t • w, p₁.2) p₁ = t * ‖w‖ := by
          rw [dist_eq_norm, show (p₁.1 + t • w, p₁.2) - p₁ = (t • w, (0 : Y)) from
            Prod.ext (by simp) (by simp)]
          change max ‖t • w‖ ‖(0 : Y)‖ = t * ‖w‖
          rw [norm_smul, Real.norm_of_nonneg ht.le, norm_zero,
            max_eq_left (mul_nonneg ht.le (norm_nonneg w))]
        linarith
      have hn' : ‖(p₁.1 + t • w, p₁.2) - p₁‖ = t * ‖w‖ := by
        rw [show (p₁.1 + t • w, p₁.2) - p₁ = (t • w, (0 : Y)) from
          Prod.ext (by simp) (by simp)]
        change max ‖t • w‖ ‖(0 : Y)‖ = t * ‖w‖
        rw [norm_smul, Real.norm_of_nonneg ht.le, norm_zero,
          max_eq_left (mul_nonneg ht.le (norm_nonneg w))]
      have happ : ξ₁ ((p₁.1 + t • w, p₁.2) - p₁) = t * ξ₁x w := by
        rw [show (p₁.1 + t • w, p₁.2) - p₁ = t • (w, (0 : Y)) from
          Prod.ext (by simp) (by simp), map_smul, smul_eq_mul]
        rfl
      rw [happ, hn'] at hi
      have hdiv : s / ‖w‖ * (t * ‖w‖) = t * s := by field_simp [hw_pos.ne']
      have hmul : t * ξ₁x w ≤ t * (α * ‖w‖ + s) := by
        have hα_le' : α * (dist (p₁.1 + t • w, p₁.2) (u, v) - dist p₁ (u, v)) ≤
            α * (t * ‖w‖) := mul_le_mul_of_nonneg_left hnd hα_pos.le
        linarith
      exact le_of_mul_le_mul_left hmul ht
    have hneg := hdir (-z); rw [map_neg, norm_neg] at hneg
    exact abs_le.mpr ⟨by linarith, hdir z⟩
  have hξ₁y_hi : ‖ξ₁y‖ ≤ 1 + α := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    have hdir : ∀ w : Y, ξ₁y w ≤ (1 + α) * ‖w‖ := fun w ↦ by
      by_cases hw : w = 0
      · simp [hw]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      refine le_of_forall_pos_le_add fun s hs ↦ ?_
      have hfr := (mem_frechetSubdiff_iff.mp hξ₁).2.2 (s / ‖w‖) (by positivity)
      obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp hfr
      let t : ℝ := δ / (2 * ‖w‖)
      have ht : 0 < t := by positivity
      have hmem : (p₁.1, p₁.2 + t • w) ∈ ball p₁ δ := by
        rw [mem_ball, dist_eq_norm]
        change max ‖p₁.1 - p₁.1‖ ‖(p₁.2 + t • w) - p₁.2‖ < δ
        rw [sub_self, norm_zero, max_eq_right (norm_nonneg _), add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg ht.le]
        have : t * ‖w‖ = δ / 2 := by dsimp only [t]; field_simp
        linarith
      have hi := hδb hmem
      simp only [φ₁, EReal.toReal_coe, EReal.coe_le_coe_iff] at hi
      have hnd : dist (p₁.1, p₁.2 + t • w) (u, v) - dist p₁ (u, v) ≤ t * ‖w‖ := by
        have := dist_triangle (p₁.1, p₁.2 + t • w) p₁ (u, v)
        have hd' : dist (p₁.1, p₁.2 + t • w) p₁ = t * ‖w‖ := by
          rw [dist_eq_norm, show (p₁.1, p₁.2 + t • w) - p₁ = ((0 : E), t • w) from
            Prod.ext (by simp) (by simp)]
          change max ‖(0 : E)‖ ‖t • w‖ = t * ‖w‖
          rw [norm_smul, Real.norm_of_nonneg ht.le, norm_zero,
            max_eq_right (mul_nonneg ht.le (norm_nonneg w))]
        linarith
      have hnn : ‖p₁.2 + t • w - w'‖ - ‖p₁.2 - w'‖ ≤ t * ‖w‖ := by
        have := norm_add_le (p₁.2 - w') (t • w)
        rw [show p₁.2 - w' + t • w = p₁.2 + t • w - w' by abel,
          norm_smul, Real.norm_of_nonneg ht.le] at this
        linarith
      have hn' : ‖(p₁.1, p₁.2 + t • w) - p₁‖ = t * ‖w‖ := by
        rw [show (p₁.1, p₁.2 + t • w) - p₁ = ((0 : E), t • w) from
          Prod.ext (by simp) (by simp)]
        change max ‖(0 : E)‖ ‖t • w‖ = t * ‖w‖
        rw [norm_smul, Real.norm_of_nonneg ht.le, norm_zero,
          max_eq_right (mul_nonneg ht.le (norm_nonneg w))]
      have happ : ξ₁ ((p₁.1, p₁.2 + t • w) - p₁) = t * ξ₁y w := by
        rw [show (p₁.1, p₁.2 + t • w) - p₁ = t • ((0 : E), w) from
          Prod.ext (by simp) (by simp), map_smul, smul_eq_mul]
        rfl
      rw [happ, hn'] at hi
      have hdiv : s / ‖w‖ * (t * ‖w‖) = t * s := by field_simp [hw_pos.ne']
      have hα_le' : α * (dist (p₁.1, p₁.2 + t • w) (u, v) - dist p₁ (u, v)) ≤
          α * (t * ‖w‖) := mul_le_mul_of_nonneg_left hnd hα_pos.le
      exact le_of_mul_le_mul_left (by linarith) ht
    have hneg := hdir (-z); rw [map_neg, norm_neg] at hneg
    exact abs_le.mpr ⟨by linarith, hdir z⟩
  have hξ₁y_lo : 1 - α ≤ ‖ξ₁y‖ := by
    have hp1w_pos : 0 < ‖p₁.2 - w'‖ := by
      have : ‖p₁.2 - v‖ < ‖v - w'‖ / 2 :=
        ((le_max_right _ _).trans_lt hp₁d).trans_le hεf_vw
      have htri2 := norm_sub_le (v - p₁.2) (w' - p₁.2)
      have hsub : (v - p₁.2) - (w' - p₁.2) = v - w' := by abel
      rw [hsub, norm_sub_rev v p₁.2, norm_sub_rev w' p₁.2] at htri2
      linarith
    let e : Y := (‖p₁.2 - w'‖)⁻¹ • (-(p₁.2 - w'))
    have he_norm : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hp1w_pos.ne']
    have hdir : 1 - α ≤ ξ₁y (-e) := by
      refine le_of_forall_pos_le_add fun s hs ↦ ?_
      have hfr := (mem_frechetSubdiff_iff.mp hξ₁).2.2 s hs
      obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp hfr
      let t : ℝ := min (δ / 2) (‖p₁.2 - w'‖ / 2)
      have ht : 0 < t := lt_min (by positivity) (by positivity)
      have hmem : (p₁.1, p₁.2 + t • e) ∈ ball p₁ δ := by
        rw [mem_ball, dist_eq_norm]
        change max ‖p₁.1 - p₁.1‖ ‖(p₁.2 + t • e) - p₁.2‖ < δ
        rw [sub_self, norm_zero, add_sub_cancel_left, max_eq_right (norm_nonneg _),
          norm_smul, Real.norm_of_nonneg ht.le, he_norm, mul_one]
        linarith [min_le_left (δ / 2) (‖p₁.2 - w'‖ / 2)]
      have hi := hδb hmem
      simp only [φ₁, EReal.toReal_coe, EReal.coe_le_coe_iff] at hi
      have h_drop : ‖p₁.2 + t • e - w'‖ = ‖p₁.2 - w'‖ - t := by
        have hcoef : 0 ≤ 1 - t * (‖p₁.2 - w'‖)⁻¹ := by
          have : t ≤ ‖p₁.2 - w'‖ / 2 := min_le_right _ _
          have : t * (‖p₁.2 - w'‖)⁻¹ ≤ 1 / 2 := by rw [mul_inv_le_iff₀ hp1w_pos]; linarith
          linarith
        have hvec : p₁.2 + t • e - w' = (1 - t * (‖p₁.2 - w'‖)⁻¹) • (p₁.2 - w') := by
          dsimp only [e]; rw [smul_smul, smul_neg, sub_smul, one_smul]; abel
        rw [hvec, norm_smul, Real.norm_of_nonneg hcoef]
        field_simp
      have hnd : dist (p₁.1, p₁.2 + t • e) (u, v) - dist p₁ (u, v) ≤ t := by
        have := dist_triangle (p₁.1, p₁.2 + t • e) p₁ (u, v)
        have hd' : dist (p₁.1, p₁.2 + t • e) p₁ = t := by
          rw [dist_eq_norm, show (p₁.1, p₁.2 + t • e) - p₁ = ((0 : E), t • e) from
            Prod.ext (by simp) (by simp)]
          change max ‖(0 : E)‖ ‖t • e‖ = t
          simp [norm_smul, abs_of_pos ht, ht.le, he_norm]
        linarith
      have hn' : ‖(p₁.1, p₁.2 + t • e) - p₁‖ = t := by
        rw [show (p₁.1, p₁.2 + t • e) - p₁ = ((0 : E), t • e) from
          Prod.ext (by simp) (by simp)]
        change max ‖(0 : E)‖ ‖t • e‖ = t
        simp [norm_smul, abs_of_pos ht, ht.le, he_norm]
      have happ : ξ₁ ((p₁.1, p₁.2 + t • e) - p₁) = -(t * ξ₁y (-e)) := by
        rw [show (p₁.1, p₁.2 + t • e) - p₁ = (-t) • ((0 : E), -e) from
          Prod.ext (by simp) (by simp [neg_smul]), map_smul, smul_eq_mul]
        change (-t) * ξ₁y (-e) = -(t * ξ₁y (-e))
        ring
      rw [h_drop, happ, hn'] at hi
      have hα_le' : α * (dist (p₁.1, p₁.2 + t • e) (u, v) - dist p₁ (u, v)) ≤ α * t :=
        mul_le_mul_of_nonneg_left hnd hα_pos.le
      exact le_of_mul_le_mul_left (by linarith) ht
    calc 1 - α ≤ ξ₁y (-e) := hdir
      _ ≤ ‖ξ₁y‖ * ‖-e‖ := (le_abs_self _).trans (ContinuousLinearMap.le_opNorm ξ₁y (-e))
      _ = ‖ξ₁y‖ := by simp [he_norm]
  have hξ₂_N : ξ₂ ∈ frechetNormalCone S p₂ :=
    mem_frechetSubdiff_indicator_compl_top_iff_mem_frechetNormalCone.mp hξ₂
  have hp₂_in_gph : ξ₂ ∈ frechetNormalCone (setGraph F) p₂ := by
    refine ⟨hξ₂_N.1.1, ?_⟩
    have hp₂_int : dist p₂ (x₀, y₀) < R := by
      have hpStar_d : dist (u, v) (x₀, y₀) ≤ 3 * R / 4 := by
        have h1 : dist (u, v) (x', y') ≤ lam := hp_dist
        have hδ_le : R / (8 * N) ≤ R / 8 :=
          div_le_div_of_nonneg_left hR.le (by norm_num) (by dsimp only [N]; linarith)
        have h4 : dist (x', y') (x₀, y₀) ≤ R / 8 := by
          rw [Prod.dist_eq]
          exact max_le
            (((mem_ball.mp hx').trans_le (min_le_left _ _)).le.trans hδ_le)
            (((mem_ball.mp hy').trans_le (min_le_left _ _)).le.trans hδ_le)
        linarith [dist_triangle (u, v) (x', y') (x₀, y₀), hlam_R]
      have hp2_lt : dist p₂ (u, v) < εf := by rwa [dist_eq_norm]
      linarith [dist_triangle p₂ (u, v) (x₀, y₀), hp2_lt.le.trans hεf_R]
    intro s hs
    change {q : E × Y | ξ₂ (q - p₂) ≤ s * ‖q - p₂‖} ∈ 𝓝[setGraph F] p₂
    rw [Metric.mem_nhdsWithin_iff]
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp (hξ₂_N.2 s hs)
    refine ⟨min r (R - dist p₂ (x₀, y₀)), lt_min hr_pos (sub_pos.mpr hp₂_int),
      fun q ⟨hqb, hqg⟩ ↦ hr ⟨ball_subset_ball (min_le_left _ _) hqb, hqg, ?_⟩⟩
    rw [mem_closedBall]
    have hqp : dist q p₂ < R - dist p₂ (x₀, y₀) :=
      (mem_ball.mp hqb).trans_le (min_le_right _ _)
    linarith [dist_triangle q p₂ (x₀, y₀)]
  let xS : StrongDual ℝ E := ξ₂.comp (ContinuousLinearMap.inl ℝ E Y)
  let yS : StrongDual ℝ Y := -(ξ₂.comp (ContinuousLinearMap.inr ℝ E Y))
  have hcop : xS.coprod (-yS) = ξ₂ :=
    ContinuousLinearMap.ext fun p ↦ by simp [xS, yS]
  have hsum_norm : ‖ξ₁ + ξ₂‖ < εf := by
    have : 0 - (ξ₁ + ξ₂) = -(ξ₁ + ξ₂) := zero_sub _
    rwa [this, norm_neg] at hsum_d
  have hsum_x : ‖ξ₁x + xS‖ ≤ εf := by
    have h1 : ‖(ξ₁ + ξ₂).comp (ContinuousLinearMap.inl ℝ E Y)‖ ≤
        ‖ξ₁ + ξ₂‖ * ‖ContinuousLinearMap.inl ℝ E Y‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have hinl : ‖ContinuousLinearMap.inl ℝ E Y‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
        change max ‖a‖ ‖(0 : Y)‖ ≤ 1 * ‖a‖; simp
    have h3 : ξ₁x + xS = (ξ₁ + ξ₂).comp (ContinuousLinearMap.inl ℝ E Y) := by
      ext a; simp [ξ₁x, xS]
    rw [h3]
    exact h1.trans ((mul_le_of_le_one_right (norm_nonneg _) hinl).trans hsum_norm.le)
  have hsum_y : ‖ξ₁y - yS‖ ≤ εf := by
    have h1 : ‖(ξ₁ + ξ₂).comp (ContinuousLinearMap.inr ℝ E Y)‖ ≤
        ‖ξ₁ + ξ₂‖ * ‖ContinuousLinearMap.inr ℝ E Y‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have hinr : ‖ContinuousLinearMap.inr ℝ E Y‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun b ↦ by
        change max ‖(0 : E)‖ ‖b‖ ≤ 1 * ‖b‖; simp
    have h3 : ξ₁y - yS = (ξ₁ + ξ₂).comp (ContinuousLinearMap.inr ℝ E Y) := by
      ext b; simp [ξ₁y, yS, sub_eq_add_neg]
    rw [h3]
    exact h1.trans ((mul_le_of_le_one_right (norm_nonneg _) hinr).trans hsum_norm.le)
  have hxS_norm : ‖xS‖ ≤ 2 / Real.sqrt N := by
    have : ‖xS‖ ≤ ‖ξ₁x + xS‖ + ‖ξ₁x‖ := by
      have := norm_sub_le (ξ₁x + xS) ξ₁x; simpa using this
    have : 2 * α = 2 / Real.sqrt N := by dsimp only [α]; ring
    linarith
  have hyS_lo' : (1 / 2 : ℝ) ≤ ‖yS‖ := by
    have : ‖ξ₁y‖ - ‖yS‖ ≤ ‖ξ₁y - yS‖ := norm_sub_norm_le _ _
    linarith
  have hyS_hi' : ‖yS‖ ≤ 2 := by
    have : ‖yS‖ - ‖ξ₁y‖ ≤ ‖ξ₁y - yS‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    linarith
  have hsq_2N : 1 / (2 * N) ≤ 1 / Real.sqrt N := by
    have hsq_le : Real.sqrt N ≤ 2 * N := by
      have : Real.sqrt N ≤ N := by rw [Real.sqrt_le_left hn1.le]; dsimp only [N]; nlinarith
      linarith
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn1) hsq_le
  refine ⟨p₂.1, p₂.2, xS, yS, hξ₂_N.1.1, ?_, ?_, hxS_norm, hyS_lo', hyS_hi', ?_⟩
  · have h1 : ‖p₂.1 - u‖ ≤ 1 / Real.sqrt N :=
      ((le_max_left _ _).trans_lt hp₂d).le.trans (hεf_N.trans hsq_2N)
    have h2 : ‖u - x'‖ ≤ 2 / Real.sqrt N := by
      have := (le_max_left _ _).trans hp_dist
      rw [dist_eq_norm] at this; exact this.trans hlam_bd
    exact (norm_sub_le_norm_sub_add_norm_sub p₂.1 u x').trans
      ((add_le_add h1 h2).trans_eq (by rw [← add_div]; norm_num; rfl))
  · have h1 : ‖p₂.2 - v‖ ≤ 1 / Real.sqrt N :=
      ((le_max_right _ _).trans_lt hp₂d).le.trans (hεf_N.trans hsq_2N)
    have h2 : ‖v - y'‖ ≤ 2 / Real.sqrt N := by
      have := (le_max_right _ _).trans hp_dist
      rw [dist_eq_norm] at this; exact this.trans hlam_bd
    exact (norm_sub_le_norm_sub_add_norm_sub p₂.2 v y').trans
      ((add_le_add h1 h2).trans_eq (by rw [← add_div]; norm_num; rfl))
  · change xS.coprod (-yS) ∈ frechetNormalCone (setGraph F) p₂
    rwa [hcop]

/-- **Mordukhovich coderivative criterion for metric regularity** ([mordukhovich2006]).
On finite-dimensional real normed spaces `E, Y`, if `F : E → Set Y` has closed graph in a closed
ball around `(x₀, y₀)` with `y₀ ∈ F x₀`, then `F` is metrically regular at `(x₀, y₀)` (for some
modulus `κ > 0`) if and only if the limiting coderivative kernel is trivial:
`∀ y*, 0 ∈ D*F(x₀, y₀)(y*) → y* = 0`. -/
@[main_result, cite mordukhovich2006
  "Theorem 4.18, Mordukhovich coderivative criterion for metric regularity"]
theorem metric_regularity_iff_coderivative_criterion
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    {F : E → Set Y} {x₀ : E} {y₀ : Y} (hy₀ : y₀ ∈ F x₀)
    (hclosed : ∃ R > 0, IsClosed (setGraph F ∩ closedBall (x₀, y₀) R)) :
    (∃ κ > 0, HasMetricRegularityAt F x₀ y₀ κ) ↔
      (∀ yStar : StrongDual ℝ Y,
        (0 : StrongDual ℝ E) ∈ limitingCoderivative F x₀ y₀ yStar → yStar = 0) := by
  constructor
  · rintro ⟨κ, hκ, hreg⟩
    exact (mordukhovich_coderivative_necessary hκ hreg).2.2
  · intro hker
    by_contra hnot
    push Not at hnot
    obtain ⟨R, hR, hcl⟩ := hclosed
    -- Extract a sequence of linear-openness failures converging to `(x₀, y₀)`.
    have h_open_fail : ∀ n : ℕ, ∃ (x : E) (y w : Y),
        x ∈ ball x₀ (min (R / (8 * ((n : ℝ) + 17))) (1 / ((n : ℝ) + 17))) ∧
        y ∈ ball y₀ (min (R / (8 * ((n : ℝ) + 17))) (1 / ((n : ℝ) + 17))) ∧
        w ∈ ball y₀ (min (R / (8 * ((n : ℝ) + 17))) (1 / ((n : ℝ) + 17))) ∧
        y ∈ F x ∧ 0 < dist w y ∧
        ∀ x' ∈ ball x (((n : ℝ) + 17) * dist w y), w ∉ F x' := by
      intro n
      have hκn : 0 < (n : ℝ) + 17 := by positivity
      let δn : ℝ := min (R / (8 * ((n : ℝ) + 17))) (1 / ((n : ℝ) + 17))
      have hδn : 0 < δn := lt_min (by positivity) (by positivity)
      let δx' : ℝ := min δn (min (δn / 2) (((n : ℝ) + 17) * (δn / 4) / 2))
      let δy' : ℝ := min δn (δn / 4)
      have hδx' : 0 < δx' := lt_min hδn (lt_min (by positivity) (by positivity))
      have hδy' : 0 < δy' := lt_min hδn (by positivity)
      by_contra hnone
      push Not at hnone
      have hloc : ∀ x ∈ ball x₀ δn, ∀ y ∈ ball y₀ δn, ∀ w ∈ ball y₀ δn, y ∈ F x →
          (setInv F w).Nonempty ∧ infDist x (setInv F w) ≤ ((n : ℝ) + 17) * dist w y := by
        intro x hx y hy w hw hyF
        by_cases heq : w = y
        · exact ⟨⟨x, heq.symm ▸ hyF⟩, by
            subst heq
            have hz : infDist x (setInv F w) = 0 :=
              infDist_zero_of_mem (s := setInv F w) (x := x) hyF
            rw [dist_self, mul_zero, hz]⟩
        have hpos : 0 < dist w y := dist_pos.mpr heq
        obtain ⟨x', hx', hwF⟩ := hnone x y w hx hy hw hyF hpos
        refine ⟨⟨x', hwF⟩, (infDist_le_dist_of_mem (s := setInv F w) hwF).trans ?_⟩
        have := mem_ball.mp hx'; rw [dist_comm] at this; exact this.le
      refine hnot ((n : ℝ) + 17) hκn ⟨hκn.le, δx', hδx', δy', hδy', fun x hx w hw y hyF ↦ ?_⟩
      by_cases hyb : y ∈ ball y₀ δn
      · exact hloc x (ball_subset_ball (min_le_left _ _) hx) y hyb w
          (ball_subset_ball (min_le_left _ _) hw) hyF
      · obtain ⟨hne, h0⟩ := hloc x₀ (mem_ball_self hδn) y₀ (mem_ball_self hδn) w
          (ball_subset_ball (min_le_left _ _) hw) hy₀
        refine ⟨hne, ?_⟩
        have hwy : δn / 2 ≤ dist w y := by
          have h1 : δn ≤ dist y y₀ := not_lt.mp (by simpa [mem_ball] using hyb)
          have h2 : dist w y₀ < δn / 4 := (mem_ball.mp hw).trans_le (min_le_right _ _)
          linarith [dist_triangle y w y₀, dist_comm w y]
        have hdx : dist x x₀ < ((n : ℝ) + 17) * (δn / 4) / 2 :=
          (mem_ball.mp hx).trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hdw : dist w y₀ < δn / 4 := (mem_ball.mp hw).trans_le (min_le_right _ _)
        have htri : infDist x (setInv F w) ≤ infDist x₀ (setInv F w) + dist x x₀ :=
          infDist_le_infDist_add_dist (s := setInv F w) (x := x) (y := x₀)
        nlinarith
    choose x' y' w' hx' hy' hw' hy'F hpos' hno_sol using h_open_fail
    -- Now apply Ekeland on `S` to `ψ_n (u, v) = ‖v - w' n‖` at `(x' n, y' n)`.
    have h_ekel : ∀ n : ℕ, ∃ (u : E) (v : Y) (xS : StrongDual ℝ E) (yS : StrongDual ℝ Y),
        (u, v) ∈ setGraph F ∧
        ‖u - x' n‖ ≤ 3 / Real.sqrt ((n : ℝ) + 17) ∧
        ‖v - y' n‖ ≤ 3 / Real.sqrt ((n : ℝ) + 17) ∧
        ‖xS‖ ≤ 2 / Real.sqrt ((n : ℝ) + 17) ∧
        ‖yS‖ ≥ 1 / 2 ∧ ‖yS‖ ≤ 2 ∧
        xS ∈ frechetCoderivative F u v yS := fun n ↦
      ekeland_coderivative_step hR hcl (hx' n) (hy' n) (hw' n) (hy'F n) (hpos' n) (hno_sol n)
    -- Extract convergent subsequence of `(xS_n, -yS_n)` with `‖xS_n‖ → 0` and `‖yS_n‖ ∈ [1/2, 2]`.
    choose un vn xSn ySn hmem_n hux hvy hxS_bd hyS_lo hyS_hi hcod_n using h_ekel
    obtain ⟨yStar, hyStar_mem, ψ, hψ_mono, hyS_lim⟩ :=
      (isCompact_closedBall (0 : StrongDual ℝ Y) 2).tendsto_subseq
        (fun n ↦ by simpa [mem_closedBall, dist_zero_right] using hyS_hi n)
    have hyStar_ne : yStar ≠ 0 := by
      have h_ge : (1 / 2 : ℝ) ≤ ‖yStar‖ :=
        ge_of_tendsto hyS_lim.norm (Eventually.of_forall fun k ↦ hyS_lo (ψ k))
      intro h0; rw [h0, norm_zero] at h_ge; linarith
    have hsq_top : Tendsto (fun k ↦ Real.sqrt ((ψ k : ℝ) + 17)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    have hsq_le_k : ∀ k : ℕ, Real.sqrt ((ψ k : ℝ) + 17) ≤ (ψ k : ℝ) + 17 := fun k ↦ by
      have hN : (0 : ℝ) < (ψ k : ℝ) + 17 := by positivity
      rw [Real.sqrt_le_left hN.le]
      have h17 : (1 : ℝ) ≤ (ψ k : ℝ) + 17 := by linarith [Nat.cast_nonneg (α := ℝ) (ψ k)]
      rw [sq]
      simpa [one_mul] using mul_le_mul_of_nonneg_right h17 hN.le
    have hsq4 : Tendsto (fun k ↦ 4 / Real.sqrt ((ψ k : ℝ) + 17)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsq_top).const_mul 4
    have hxS_lim : Tendsto (fun k ↦ xSn (ψ k)) atTop (𝓝 (0 : StrongDual ℝ E)) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ hxS_bd (ψ k)) ?_)
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsq_top).const_mul 2
    have hu_lim : Tendsto (fun k ↦ un (ψ k)) atTop (𝓝 x₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsq4
      have h2 : ‖x' (ψ k) - x₀‖ ≤ 1 / Real.sqrt ((ψ k : ℝ) + 17) := by
        have := (mem_ball.mp (hx' (ψ k))).trans_le (min_le_right _ _)
        rw [dist_eq_norm] at this
        exact this.le.trans (one_div_le_one_div_of_le (by positivity) (hsq_le_k k))
      have hadd : 3 / Real.sqrt ((ψ k : ℝ) + 17) + 1 / Real.sqrt ((ψ k : ℝ) + 17) =
          4 / Real.sqrt ((ψ k : ℝ) + 17) := by rw [← add_div]; norm_num
      exact (norm_sub_le_norm_sub_add_norm_sub (un (ψ k)) (x' (ψ k)) x₀).trans
        ((add_le_add (hux (ψ k)) h2).trans_eq hadd)
    have hv_lim : Tendsto (fun k ↦ vn (ψ k)) atTop (𝓝 y₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsq4
      have h2 : ‖y' (ψ k) - y₀‖ ≤ 1 / Real.sqrt ((ψ k : ℝ) + 17) := by
        have := (mem_ball.mp (hy' (ψ k))).trans_le (min_le_right _ _)
        rw [dist_eq_norm] at this
        exact this.le.trans (one_div_le_one_div_of_le (by positivity) (hsq_le_k k))
      have hadd : 3 / Real.sqrt ((ψ k : ℝ) + 17) + 1 / Real.sqrt ((ψ k : ℝ) + 17) =
          4 / Real.sqrt ((ψ k : ℝ) + 17) := by rw [← add_div]; norm_num
      exact (norm_sub_le_norm_sub_add_norm_sub (vn (ψ k)) (y' (ψ k)) y₀).trans
        ((add_le_add (hvy (ψ k)) h2).trans_eq hadd)
    have h0_cod : (0 : StrongDual ℝ E) ∈ limitingCoderivative F x₀ y₀ yStar := by
      refine ⟨fun k ↦ (un (ψ k), vn (ψ k)), fun k ↦ (xSn (ψ k)).coprod (-(ySn (ψ k))),
        fun k ↦ hcod_n (ψ k), hu_lim.prodMk_nhds hv_lim, ?_⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hxS_lim (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hyS_lim (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have h1 : ‖xSn (ψ k)‖ < ε / 2 := by
        simpa [dist_zero_right] using hN₁ k ((le_max_left _ _).trans hk)
      have h2 : ‖ySn (ψ k) - yStar‖ < ε / 2 := by
        simpa [dist_eq_norm] using hN₂ k ((le_max_right _ _).trans hk)
      rw [dist_eq_norm]
      have hbd : ‖(xSn (ψ k)).coprod (-(ySn (ψ k))) - (0 : StrongDual ℝ E).coprod (-yStar)‖ ≤
          ‖xSn (ψ k)‖ + ‖ySn (ψ k) - yStar‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
        have happ : ((xSn (ψ k)).coprod (-(ySn (ψ k))) -
            (0 : StrongDual ℝ E).coprod (-yStar)) p =
            xSn (ψ k) p.1 - (ySn (ψ k) - yStar) p.2 := by
          simp only [sub_apply, ContinuousLinearMap.coprod_apply,
            zero_apply, neg_apply, zero_add]
          ring
        rw [happ]
        calc ‖xSn (ψ k) p.1 - (ySn (ψ k) - yStar) p.2‖
            ≤ ‖xSn (ψ k) p.1‖ + ‖(ySn (ψ k) - yStar) p.2‖ := norm_sub_le _ _
          _ ≤ ‖xSn (ψ k)‖ * ‖p.1‖ + ‖ySn (ψ k) - yStar‖ * ‖p.2‖ :=
              add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
          _ ≤ ‖xSn (ψ k)‖ * ‖p‖ + ‖ySn (ψ k) - yStar‖ * ‖p‖ :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
          _ = (‖xSn (ψ k)‖ + ‖ySn (ψ k) - yStar‖) * ‖p‖ := by rw [← add_mul]
      exact hbd.trans_lt (by simpa only [add_halves] using add_lt_add h1 h2)
    exact hyStar_ne (hker yStar h0_cod)

end Coderivatives

end OptimizationDynamics.ConvexAnalysis
