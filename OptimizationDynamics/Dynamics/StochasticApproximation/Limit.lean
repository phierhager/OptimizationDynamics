/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.StochasticApproximation.DifferentialInclusion
public import OptimizationDynamics.Dynamics.LimitSet
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Meta.Provenance

/-!
# Limit trajectories for perturbed differential inclusions

For a bounded perturbed solution of a finite-dimensional Marchaud inclusion,
the translates of the compensated trajectory are eventually equi-Lipschitz
on every compact time interval. The vanishing noise increments allow the
same limit for the original trajectory. Closed graph and convexity identify
locally uniform limits as entire solutions of the inclusion.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Marchaud drift hypothesis in the sign convention `x' ∈ -A(x)`. The graph
is closed and the fibers are nonempty, convex and bounded by linear growth. -/
structure IsMarchaudDrift (A : E → Set E) : Prop where
  nonempty : ∀ x, (A x).Nonempty
  convex : ∀ x, Convex ℝ (A x)
  closedGraph : IsClosed {p : E × E | p.2 ∈ A p.1}
  linearGrowth : ∃ C : NNReal, ∀ x v, v ∈ A x → ‖v‖ ≤ (C : ℝ) * (1 + ‖x‖)

/-- An entire solution of the negative-drift inclusion, locally absolutely
continuous with the velocity condition almost everywhere. -/
structure IsDifferentialInclusionSolution (A : E → Set E) (y : ℝ → E) : Prop where
  absolutelyContinuous : ∀ a b, AbsolutelyContinuousOnInterval y a b
  velocity : ∀ᵐ t : ℝ, ∃ d : E, HasDerivAt y d t ∧ -d ∈ A (y t)

variable {A : E → Set E} {x w : ℝ → E}

theorem IsMarchaudDrift.isClosed_value (hA : IsMarchaudDrift A) (p : E) :
    IsClosed (A p) :=
  hA.closedGraph.preimage (continuous_const.prodMk continuous_id)

omit [NormedSpace ℝ E] in
private theorem norm_le_of_dist_lt {p q : E} {r : ℝ} (h : dist p q < r) :
    ‖p‖ ≤ ‖q‖ + r := by
  calc
    ‖p‖ ≤ ‖p - q‖ + ‖q‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by linarith only [dist_eq_norm p q ▸ h]

private theorem linear_increment_le_of_ae_deriv
    {z : ℝ → E} {a b c : ℝ} (hab : a ≤ b) (hAC : AbsolutelyContinuousOnInterval z a b)
    (ℓ : StrongDual ℝ E)
    (h : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b), ∃ d, HasDerivAt z d t ∧ ℓ d ≤ c) :
    ℓ (z b - z a) ≤ c * (b - a) := by
  have hAC' := ℓ.lipschitzWith.comp_absolutelyContinuousOnInterval hAC
  have hder : deriv (ℓ ∘ z) ≤ᵐ[volume.restrict (Icc a b)] fun _ ↦ c := by
    filter_upwards [h] with t ht
    obtain ⟨d, hd, hc⟩ := ht
    rw [(ℓ.hasFDerivAt.comp_hasDerivAt t hd).deriv]
    exact hc
  have hh := intervalIntegral.integral_mono_ae_restrict hab hAC'.intervalIntegrable_deriv
    intervalIntegrable_const hder
  rw [hAC'.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul] at hh
  simpa only [map_sub, Function.comp_apply, mul_comm] using hh

private theorem norm_increment_le_of_ae_deriv
    {z : ℝ → E} {a b c : ℝ} (hab : a ≤ b) (hAC : AbsolutelyContinuousOnInterval z a b)
    (h : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b), ∃ d, HasDerivAt z d t ∧ ‖d‖ ≤ c) :
    ‖z b - z a‖ ≤ c * (b - a) := by
  obtain ⟨ℓ, hℓ, heq⟩ := exists_dual_vector'' ℝ (z b - z a)
  have heq' : ℓ (z b - z a) = ‖z b - z a‖ := by simpa using heq
  rw [← heq']
  apply linear_increment_le_of_ae_deriv hab hAC ℓ
  filter_upwards [h] with t ht
  obtain ⟨d, hd, hc⟩ := ht
  refine ⟨d, hd, ?_⟩
  calc
    ℓ d ≤ ‖ℓ d‖ := le_abs_self _
    _ ≤ ‖ℓ‖ * ‖d‖ := ℓ.le_opNorm _
    _ ≤ c := by nlinarith only [hc, hℓ, mul_le_mul_of_nonneg_right hℓ (norm_nonneg d)]

private theorem IsMarchaudDrift.exists_linear_bound_near [FiniteDimensional ℝ E]
    (hA : IsMarchaudDrift A) (p : E) (ℓ : StrongDual ℝ E) (c : ℝ)
    (h : ∀ v ∈ A p, ℓ v < c) :
    ∃ r > 0, ∀ q, dist q p < r → ∀ v ∈ A q, ℓ v ≤ c := by
  obtain ⟨C, hC⟩ := hA.linearGrowth
  let M := (C : ℝ) * (1 + (‖p‖ + 1))
  let bad : Set (E × E) :=
    (Metric.closedBall p 1 ×ˢ Metric.closedBall 0 M) ∩
      {s | s.2 ∈ A s.1} ∩ {s | c ≤ ℓ s.2}
  have hbad : IsCompact bad :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset
      (((Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).inter hA.closedGraph).inter
        (isClosed_le continuous_const (ℓ.continuous.comp continuous_snd)))
      (fun _ hs ↦ hs.1.1)
  have hc : IsClosed (Prod.fst '' bad) := (hbad.image continuous_fst).isClosed
  have hp : p ∉ Prod.fst '' bad := by
    rintro ⟨⟨q, v⟩, hv, rfl⟩
    exact (not_le_of_gt (h v hv.1.2)) hv.2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl p hp
  refine ⟨min r 1, lt_min hr one_pos, fun q hq v hv ↦ le_of_not_ge ?_⟩
  intro hvc
  have hq₁ : dist q p ≤ 1 := (hq.trans_le (min_le_right _ _)).le
  have hlip := hC q v hv
  have hv₁ : ‖v‖ ≤ M := hlip.trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (norm_le_of_dist_lt
      (hq.trans_le (min_le_right _ _))) _) C.coe_nonneg)
  exact (hball (show q ∈ Metric.ball p r from hq.trans_le (min_le_left _ _)))
    ⟨(q, v), ⟨⟨⟨hq₁, by simpa [Metric.mem_closedBall, dist_zero_right] using hv₁⟩, hv⟩, hvc⟩, rfl⟩

private theorem IsMarchaudDrift.exists_lipschitz_compensated
    (hA : IsMarchaudDrift A) (h : IsDifferentialInclusionPerturbedSolution A x w)
    {R : ℝ} (hR : ∀ t ≥ 0, ‖x t‖ ≤ R) :
    ∃ M : NNReal, ∃ B : ℝ, LipschitzOnWith M (fun t ↦ x t + w t) (Ici B) := by
  obtain ⟨C, hC⟩ := hA.linearGrowth
  obtain ⟨δ, hδ, hvel⟩ := h.velocity
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hδ.eventually (gt_mem_nhds one_pos))
  have hRp : 0 ≤ R := (norm_nonneg _).trans (hR 0 le_rfl)
  let M : NNReal := ⟨(C : ℝ) * (1 + (R + 1)) + 1, by positivity⟩
  refine ⟨M, max 0 B, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro a ha b hb
  suffices hh : ∀ {s t : ℝ}, s ∈ Ici (max 0 B) → t ∈ Ici (max 0 B) → s ≤ t →
      dist (x s + w s) (x t + w t) ≤ (M : ℝ) * dist s t by
    rcases le_total a b with hab | hba
    · exact hh ha hb hab
    · simpa only [dist_comm] using hh hb ha hba
  intro s t hs ht hst
  have hs₀ : 0 ≤ s := (le_max_left _ _).trans hs
  have ht₀ := hs₀.trans hst
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub, dist_comm, dist_eq_norm]
  apply norm_increment_le_of_ae_deriv hst
    ((h.absolutelyContinuous hs₀ ht₀).1.add (h.absolutelyContinuous hs₀ ht₀).2)
  filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ici).mp hvel),
    ae_restrict_mem measurableSet_Icc] with a ha ha'
  have ha₀ : 0 ≤ a := hs₀.trans ha'.1
  obtain ⟨d, e, hd, he, q, v, hq, hv, hdv⟩ := ha ha₀
  have haB : B ≤ a := ((le_max_right _ _).trans hs).trans ha'.1
  have hq' := (norm_le_of_dist_lt ((dist_comm q _ ▸ hq).trans (hB a haB))).trans
    (add_le_add_left (hR a ha₀) 1)
  refine ⟨d + e, hd.add he, ?_⟩
  calc
    ‖d + e‖ = ‖-(d + e)‖ := (norm_neg _).symm
    _ ≤ ‖v‖ + 1 := norm_le_of_dist_lt (hdv.trans (hB a haB))
    _ ≤ (M : ℝ) := add_le_add_left
      ((hC q v hv).trans (mul_le_mul_of_nonneg_left (add_le_add_right hq' _) C.coe_nonneg)) _

private theorem eventually_noise_close_on_interval
    (h : IsDifferentialInclusionPerturbedSolution A x w)
    (a b ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ s ∈ Icc a b, ‖w (t + s) - w t‖ ≤ ε := by
  let A₀ := min a 0
  let B₀ := max b 0
  have hshift : Tendsto (fun t : ℝ ↦ t + A₀) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [hshift.eventually (h.noise (B₀ - A₀) (ε / 2) (half_pos hε))] with t ht
  intro s hs
  change ∀ r ∈ Icc (t + A₀) ((t + A₀) + (B₀ - A₀)), ‖w r - w (t + A₀)‖ ≤ ε / 2 at ht
  have ht₀ : t ∈ Icc (t + A₀) ((t + A₀) + (B₀ - A₀)) := by
    have ha : A₀ ≤ 0 := min_le_right _ _
    have hb : 0 ≤ B₀ := le_max_right _ _
    exact ⟨by linarith only [ha], by linarith only [hb]⟩
  have hs' : t + s ∈ Icc (t + A₀) ((t + A₀) + (B₀ - A₀)) := by
    have ha : A₀ ≤ s := (min_le_left _ _).trans hs.1
    have hb : s ≤ B₀ := hs.2.trans (le_max_left _ _)
    exact ⟨by linarith only [ha], by linarith only [hb]⟩
  calc
    _ ≤ ‖w (t + s) - w (t + A₀)‖ + ‖w t - w (t + A₀)‖ :=
      by simpa only [norm_sub_rev (w (t + A₀)) (w t)] using
        norm_sub_le_norm_sub_add_norm_sub (w (t + s)) (w (t + A₀)) (w t)
    _ ≤ _ := (add_le_add (ht _ hs') (ht _ ht₀)).trans_eq (add_halves ε)

private def compensatedTranslate (x w : ℝ → E) (t s : ℝ) : E :=
  x (t + s) + w (t + s) - w t

omit [NormedSpace ℝ E] in
private theorem eventually_lipschitz_compensatedTranslate {M : NNReal} {B : ℝ}
    (hL : LipschitzOnWith M (fun t ↦ x t + w t) (Ici B)) (a b : ℝ) :
    ∀ᶠ t : ℝ in atTop, LipschitzOnWith M (compensatedTranslate x w t) (Icc a b) := by
  filter_upwards [eventually_ge_atTop (B - a)] with t ht
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  have ht' : B ≤ t + a := by linarith only [ht]
  have h := hL.dist_le_mul (t + u) (ht'.trans (add_le_add_right hu.1 _))
    (t + v) (ht'.trans (add_le_add_right hv.1 _))
  simpa only [compensatedTranslate, dist_sub_right, Real.dist_eq, add_sub_add_left_eq_sub] using h

omit [NormedSpace ℝ E] in
private theorem tendstoUniformlyOn_of_eventually_lipschitz {g : ℝ → ℝ → E} {y : ℝ → E}
    {l : Filter ℝ} {M : NNReal} {K : Set ℝ} (hK : IsCompact K)
    (hy : LipschitzWith M y) (hg : ∀ s, Tendsto (fun t ↦ g t s) l (𝓝 (y s)))
    (hL : ∀ᶠ t in l, LipschitzOnWith M (g t) K) : TendstoUniformlyOn g y l K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε / (3 * ((M : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hM : (M : ℝ) * δ ≤ ε / 3 := by
    dsimp only [δ]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity : 0 < 3 * ((M : ℝ) + 1))
      (by norm_num : (0 : ℝ) < 3)]
    nlinarith only [hε]
  obtain ⟨S, hSK, hS, hcover⟩ := hK.finite_cover_balls hδ
  have hSconv : ∀ᶠ t in l, ∀ s ∈ S, dist (y s) (g t s) < ε / 3 :=
    (eventually_all_finite hS).mpr fun s _ ↦ by
      simpa only [dist_comm] using Metric.tendsto_nhds.mp (hg s) (ε / 3) (by positivity)
  filter_upwards [hL, hSconv] with t ht hnear
  intro s hs
  obtain ⟨c, hc, hsc⟩ := mem_iUnion₂.mp (hcover hs)
  have hc' : c ∈ K := hSK hc
  have hδ' : dist s c ≤ δ := (Metric.mem_ball.mp hsc).le
  have h₁ := (hy.dist_le_mul s c).trans (mul_le_mul_of_nonneg_left hδ' M.coe_nonneg)
  have h₂ := (ht.dist_le_mul s hs c hc').trans (mul_le_mul_of_nonneg_left hδ' M.coe_nonneg)
  have htri := dist_triangle4 (y s) (y c) (g t c) (g t s)
  rw [dist_comm (g t c) (g t s)] at htri
  linarith only [h₁, h₂, htri, hnear c hc, hM]

private theorem isSolution_of_uniformlyOn_compensated [FiniteDimensional ℝ E]
    (hA : IsMarchaudDrift A) (h : IsDifferentialInclusionPerturbedSolution A x w)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ atTop) {y : ℝ → E} {M : NNReal}
    (hy : LipschitzWith M y)
    (hcomp : ∀ a b, TendstoUniformlyOn (compensatedTranslate x w) y l (Icc a b))
    (hx : ∀ a b, TendstoUniformlyOn (fun t s : ℝ ↦ x (t + s)) y l (Icc a b)) :
    IsDifferentialInclusionSolution A y := by
  refine ⟨fun _ _ ↦ hy.lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
  filter_upwards [hy.ae_differentiableAt_real] with s hd
  refine ⟨deriv y s, hd.hasDerivAt, ?_⟩
  by_contra hb
  obtain ⟨ℓ, c, hc, hcd⟩ :=
    geometric_hahn_banach_closed_point (hA.convex (y s)) (hA.isClosed_value (y s)) hb
  obtain ⟨r, hr, hball⟩ := hA.exists_linear_bound_near (y s) ℓ c hc
  let e := (ℓ (-deriv y s) - c) / 2
  have he : 0 < e := half_pos (sub_pos.mpr hcd)
  let η := min (r / 4) (e / (‖ℓ‖ + 1))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη' : ‖ℓ‖ * η ≤ e := by
    calc
      _ ≤ ‖ℓ‖ * (e / (‖ℓ‖ + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)
      _ ≤ _ := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < ‖ℓ‖ + 1)]
        nlinarith only [he]
  let ρ := r / (4 * ((M : ℝ) + 1))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hrad : ∀ q ∈ Icc s (s + ρ), dist (y q) (y s) ≤ r / 4 := by
    intro q hq
    have hh := hy.dist_le_mul q s
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq.1)] at hh
    calc
      _ ≤ _ := hh.trans (mul_le_mul_of_nonneg_left
        (sub_le_iff_le_add.mpr (by simpa only [add_comm] using hq.2)) M.coe_nonneg)
      _ ≤ _ := by
        dsimp only [ρ]
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity : 0 < 4 * ((M : ℝ) + 1))
          (by norm_num : (0 : ℝ) < 4)]
        nlinarith only [hr]
  obtain ⟨δ, hδ, hvel⟩ := h.velocity
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hδ.eventually (gt_mem_nhds hη))
  have hinc (v : ℝ) (hv : 0 ≤ v) (hvρ : v ≤ ρ) :
      (-ℓ) (y (s + v) - y s) ≤ (c + e) * v := by
    have hnear := (Metric.tendstoUniformlyOn_iff.mp (hx s (s + ρ))) (r / 4) (by positivity)
    have ht₀ := (eventually_ge_atTop (max 0 B - s)).filter_mono hl
    have hlim (u : ℝ) (hu : u ∈ Icc s (s + ρ)) :=
      (hcomp s (s + ρ)).tendsto_at hu
    have hlim' := (-ℓ).continuous.continuousAt.tendsto.comp
      ((hlim (s + v) ⟨by linarith only [hv], by linarith only [hvρ]⟩).sub
        (hlim s ⟨le_rfl, by linarith only [hρ]⟩))
    apply le_of_tendsto hlim'
    filter_upwards [hnear, ht₀] with t htnear ht
    have ht' : max 0 B ≤ t + s := by linarith only [ht]
    have hs' : 0 ≤ t + s := (le_max_left _ _).trans ht'
    have hst : t + s ≤ t + (s + v) := by linarith only [hv]
    have ht'₀ := hs'.trans hst
    have hincr := linear_increment_le_of_ae_deriv hst
      ((h.absolutelyContinuous hs' ht'₀).1.add (h.absolutelyContinuous hs' ht'₀).2) (-ℓ)
      (c := c + e) ?_
    · change (-ℓ) (compensatedTranslate x w t (s + v) - compensatedTranslate x w t s) ≤ _
      rw [show t + (s + v) - (t + s) = v by ring] at hincr
      simpa only [compensatedTranslate, Pi.add_apply, sub_sub_sub_cancel_right] using hincr
    filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ici).mp hvel),
      ae_restrict_mem measurableSet_Icc] with τ hτ hτ'
    have hτ₀ := hs'.trans hτ'.1
    have hτB := ((le_max_right _ _).trans ht').trans hτ'.1
    obtain ⟨d₁, d₂, hd₁, hd₂, q, z, hq, hz, hdz⟩ := hτ hτ₀
    have hσ : τ - t ∈ Icc s (s + ρ) := by
      exact ⟨by linarith only [hτ'.1], by linarith only [hτ'.2, hvρ]⟩
    have hclose := htnear (τ - t) hσ
    rw [add_sub_cancel] at hclose
    have hdistq : dist q (y s) < r := by
      have hh := dist_triangle4 q (x τ) (y (τ - t)) (y s)
      rw [dist_comm q (x τ), dist_comm (x τ) (y (τ - t))] at hh
      have hδ' := (hB τ hτB).trans_le (min_le_left (r / 4) (e / (‖ℓ‖ + 1)))
      linarith only [hh, hq, hclose, hrad _ hσ, hδ', hr]
    refine ⟨d₁ + d₂, hd₁.add hd₂, ?_⟩
    have hn : ‖-(d₁ + d₂) - z‖ ≤ η := by
      rw [← dist_eq_norm]
      exact (hdz.trans (hB τ hτB)).le
    have hℓ := (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
    have hadd : ℓ (-(d₁ + d₂)) - ℓ z ≤ e := by
      rw [← map_sub]
      have hreal : ℓ (-(d₁ + d₂) - z) ≤ ‖ℓ (-(d₁ + d₂) - z)‖ := le_abs_self _
      exact hreal.trans (hℓ.trans hη')
    change -ℓ (d₁ + d₂) ≤ c + e
    rw [← map_neg]
    linarith only [hadd, hball q hdistq z hz]
  have hder := (-ℓ).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt
  have hle : (-ℓ) (deriv y s) ≤ c + e := by
    apply le_of_tendsto hder.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin,
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) (Iio_mem_nhds hρ)] with v hv hvρ
    have hv' : 0 < v := hv
    have hvρ' : v < ρ := hvρ
    simp only [Function.comp_apply, smul_eq_mul, ← map_sub, ← div_eq_inv_mul]
    exact (div_le_iff₀ hv').mpr (hinc v hv'.le hvρ'.le)
  change -ℓ (deriv y s) ≤ c + e at hle
  rw [← map_neg] at hle
  dsimp only [e] at hle
  linarith only [hle, hcd]

variable [FiniteDimensional ℝ E]

/-- Every filter of arbitrarily late times contains a finer filter on which
the translates of a bounded perturbed solution converge locally uniformly.
The limiting entire solution lies in the trajectory's omega-limit set. This
is the translation compactness argument for [benaim2005], Theorem 4.2. -/
@[main_result, cite benaim2005 "Theorem 4.2, limits of time translates" (relation := specializes)]
theorem IsDifferentialInclusionPerturbedSolution.exists_limit_of_translates
    (h : IsDifferentialInclusionPerturbedSolution A x w) (hA : IsMarchaudDrift A)
    {R : ℝ} (hR : ∀ t ≥ 0, ‖x t‖ ≤ R) {l : Filter ℝ} [l.NeBot] (hl : l ≤ atTop) :
    ∃ (U : Ultrafilter ℝ) (y : ℝ → E), (U : Filter ℝ) ≤ l ∧
      IsDifferentialInclusionSolution A y ∧
      (∀ s, y s ∈ trajectoryLimitSet atTop x) ∧
      ∀ a b, TendstoUniformlyOn (fun t s : ℝ ↦ x (t + s)) y U (Icc a b) := by
  let f (t s : ℝ) := x (max 0 (t + s))
  let K : Set (ℝ → E) := Set.pi univ (fun _ ↦ Metric.closedBall (0 : E) R)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  have hf : ∀ t, f t ∈ K := by
    intro t s _
    simpa only [Metric.mem_closedBall, dist_zero_right, f] using
      hR (max 0 (t + s)) (le_max_left _ _)
  have hmap : map f l ≤ 𝓟 K := by
    rw [map_le_iff_le_comap, comap_principal, le_principal_iff]
    exact Eventually.of_forall hf
  obtain ⟨y, _, hy⟩ := hK.exists_mapClusterPt hmap
  obtain ⟨U, hU, hUf⟩ := mapClusterPt_iff_ultrafilter.mp hy
  have hlate : (U : Filter ℝ) ≤ atTop := hU.trans hl
  have hlim (s : ℝ) : Tendsto (fun t : ℝ ↦ x (t + s)) U (𝓝 (y s)) := by
    refine (tendsto_pi_nhds.mp hUf s).congr' ?_
    filter_upwards [(eventually_ge_atTop (-s)).filter_mono hlate] with t ht
    simp only [f, max_eq_right (by linarith only [ht] : 0 ≤ t + s)]
  obtain ⟨M, B, hM⟩ := hA.exists_lipschitz_compensated h hR
  have hG (a b : ℝ) :
      ∀ᶠ t in U, LipschitzOnWith M (compensatedTranslate x w t) (Icc a b) :=
    (eventually_lipschitz_compensatedTranslate hM a b).filter_mono hlate
  have hclose (s : ℝ) : Tendsto (fun t ↦ w (t + s) - w t) U (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(eventually_noise_close_on_interval h s s (ε / 2)
      (half_pos hε)).filter_mono hlate] with t ht
    rw [dist_zero_right]
    exact (ht s ⟨le_rfl, le_rfl⟩).trans_lt (half_lt_self hε)
  have hY (s : ℝ) : Tendsto (fun t ↦ compensatedTranslate x w t s) U (𝓝 (y s)) := by
    simpa only [compensatedTranslate, add_sub_assoc, add_zero] using (hlim s).add (hclose s)
  have hyL : LipschitzWith M y := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    apply le_of_tendsto ((hY a).dist (hY b))
    filter_upwards [hG (min a b) (max a b)] with t ht
    exact ht.dist_le_mul a ⟨min_le_left _ _, le_max_left _ _⟩
      b ⟨min_le_right _ _, le_max_right _ _⟩
  have hconv (a b : ℝ) : TendstoUniformlyOn (compensatedTranslate x w) y U (Icc a b) :=
    tendstoUniformlyOn_of_eventually_lipschitz isCompact_Icc hyL hY (hG a b)
  have hconv' (a b : ℝ) : TendstoUniformlyOn (fun t s : ℝ ↦ x (t + s)) y U (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hconv a b) (ε / 2) (half_pos hε),
      (eventually_noise_close_on_interval h a b (ε / 2) (half_pos hε)).filter_mono hlate]
      with t ht hw s hs
    have hdiff : dist (compensatedTranslate x w t s) (x (t + s)) ≤ ε / 2 := by
      rw [dist_eq_norm, compensatedTranslate, add_sub_assoc, add_sub_cancel_left]
      exact hw s hs
    exact (dist_triangle _ _ _).trans_lt (by linarith only [ht s hs, hdiff])
  refine ⟨U, y, hU, isSolution_of_uniformlyOn_compensated hA h hlate hyL hconv hconv',
    fun s ↦ mem_trajectoryLimitSet.mpr ?_, hconv'⟩
  have hshift : Tendsto (fun t : ℝ ↦ t + s) U atTop :=
    (tendsto_atTop_add_const_right atTop s tendsto_id).mono_left hlate
  exact (hlim s).mapClusterPt.of_comp hshift

/-- A late time window of a bounded perturbed solution can be approximated
arbitrarily closely by an entire solution in its omega-limit set. This
strengthens the finite-window conclusion of [benaim2005], Theorem 4.2,
by recording the range of the approximating solution. -/
@[main_result, cite benaim2005 "Theorem 4.2, asymptotic pseudotrajectories"
  (relation := specializes)]
theorem IsDifferentialInclusionPerturbedSolution.eventually_shadow_omegaLimit
    (h : IsDifferentialInclusionPerturbedSolution A x w) (hA : IsMarchaudDrift A)
    {R : ℝ} (hR : ∀ t ≥ 0, ‖x t‖ ≤ R) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∃ y : ℝ → E,
      IsDifferentialInclusionSolution A y ∧
      (∀ s, y s ∈ trajectoryLimitSet atTop x) ∧
      ∀ s ∈ Icc 0 T, dist (y s) (x (t + s)) < ε := by
  let good (t : ℝ) := ∃ y : ℝ → E,
    IsDifferentialInclusionSolution A y ∧
    (∀ s, y s ∈ trajectoryLimitSet atTop x) ∧
    ∀ s ∈ Icc 0 T, dist (y s) (x (t + s)) < ε
  change ∀ᶠ t in atTop, good t
  by_contra hbad
  have hfreq : ∃ᶠ t : ℝ in atTop, ¬ good t := by
    simpa only [Filter.Frequently, not_not] using hbad
  let l := atTop ⊓ 𝓟 {t | ¬good t}
  let _ : l.NeBot := frequently_iff_neBot.mp hfreq
  obtain ⟨U, y, hU, hy, hyK, hconv⟩ :=
    h.exists_limit_of_translates hA hR (l := l) inf_le_left
  have hneg : ∀ᶠ t in U, ¬good t :=
    (hU.trans inf_le_right) (mem_principal_self _)
  have hpos : ∀ᶠ t in U, good t :=
    (Metric.tendstoUniformlyOn_iff.mp (hconv 0 T) ε hε).mono fun _ ht ↦ ⟨y, hy, hyK, ht⟩
  obtain ⟨t, h₁, h₂⟩ := (hneg.and hpos).exists
  exact h₁ h₂

/-- Each omega-limit point of a bounded perturbed solution is the time-zero
point of an entire solution staying in that omega-limit set. This is the
invariance conclusion for limit sets of [benaim2005], Theorem 3.6. -/
@[main_result, cite benaim2005 "Theorem 3.6, invariance of the limit set"
  (relation := specializes)]
theorem IsDifferentialInclusionPerturbedSolution.omegaLimit_isWeaklyInvariant
    (h : IsDifferentialInclusionPerturbedSolution A x w) (hA : IsMarchaudDrift A)
    {R : ℝ} (hR : ∀ t ≥ 0, ‖x t‖ ≤ R) {p : E} (hp : p ∈ trajectoryLimitSet atTop x) :
    ∃ y : ℝ → E, y 0 = p ∧ IsDifferentialInclusionSolution A y ∧
      ∀ s, y s ∈ trajectoryLimitSet atTop x := by
  obtain ⟨U, hU, hp'⟩ := mapClusterPt_iff_ultrafilter.mp (mem_trajectoryLimitSet.mp hp)
  obtain ⟨W, y, hW, hy, hyK, hconv⟩ := h.exists_limit_of_translates hA hR hU
  have hY := (hconv 0 0).tendsto_at (show (0 : ℝ) ∈ Icc 0 0 from ⟨le_rfl, le_rfl⟩)
  have hY' : Tendsto x W (𝓝 (y 0)) := by simpa only [add_zero] using hY
  exact ⟨y, tendsto_nhds_unique hY' (hp'.mono_left hW), hy, hyK⟩

omit [FiniteDimensional ℝ E] in
/-- Bounded perturbed solutions under the Marchaud growth condition are
uniformly continuous on the forward time axis. -/
theorem IsDifferentialInclusionPerturbedSolution.uniformContinuousOn
    (h : IsDifferentialInclusionPerturbedSolution A x w) (hA : IsMarchaudDrift A)
    {R : ℝ} (hR : ∀ t ≥ 0, ‖x t‖ ≤ R) : UniformContinuousOn x (Ici 0) := by
  obtain ⟨M, B, hM⟩ := hA.exists_lipschitz_compensated h hR
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp (h.noise 1 (ε / 2) (half_pos hε))
  let C := max 0 (max T B)
  have hC : 0 ≤ C := le_max_left _ _
  have hCT : T ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCB : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hpos : 0 ≤ C + 1 := by positivity
  have hcont : ContinuousOn x (Icc 0 (C + 1)) := by
    simpa only [uIcc_of_le hpos] using (h.absolutelyContinuous le_rfl hpos).1.continuousOn
  obtain ⟨δ, hδ, hinit⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) ε hε
  let e := ε / (2 * ((M : ℝ) + 1))
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨min δ (min 1 e), lt_min hδ (lt_min zero_lt_one he), ?_⟩
  have hle (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≤ t)
      (hd : dist s t < min δ (min 1 e)) : dist (x s) (x t) < ε := by
    have hdist : dist s t = t - s := Real.dist_eq s t ▸
      (by rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub])
    have hn : dist s t < 1 := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    by_cases hcs : C ≤ s
    · have hct := hcs.trans hst
      have hw : ‖w t - w s‖ ≤ ε / 2 := hT s (hCT.trans hcs) t
        ⟨hst, by linarith only [hn, hdist]⟩
      have hd' : dist s t < e := hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hmul : (M : ℝ) * dist s t < ε / 2 := by
        have hn' := (lt_div_iff₀ (by positivity : 0 < 2 * ((M : ℝ) + 1))).mp hd'
        nlinarith only [hn', dist_nonneg (x := s) (y := t)]
      rw [dist_eq_norm, show x s - x t = (x s + w s - (x t + w t)) + (w t - w s) by abel]
      have hnorm := hM.dist_le_mul s (hCB.trans hcs) t (hCB.trans hct)
      rw [dist_eq_norm] at hnorm
      linarith only [norm_add_le (x s + w s - (x t + w t)) (w t - w s), hmul, hw, hnorm]
    · have hs' : s ≤ C := (lt_of_not_ge hcs).le
      exact hinit s ⟨hs, by linarith only [hs']⟩ t
        ⟨ht, by linarith only [hs', hn, hdist]⟩ (hd.trans_le (min_le_left _ _))
  intro s hs t ht hd
  rcases le_total s t with hst | hts
  · exact hle s t hs ht hst hd
  · rw [dist_comm]
    exact hle t s ht hs hts (by rwa [dist_comm])

/-- An asymptotic pseudotrajectory is uniformly continuous on forward time
and approaches the family of entire inclusion solutions on each finite
forward window. -/
structure IsDifferentialInclusionAPT (A : E → Set E) (x : ℝ → E) : Prop where
  uniformContinuousOn : UniformContinuousOn x (Ici 0)
  shadow : ∀ T ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∃ y : ℝ → E,
    IsDifferentialInclusionSolution A y ∧ ∀ s ∈ Icc 0 T, dist (y s) (x (t + s)) < ε

/-- A bounded perturbed solution of the Marchaud inclusion is an asymptotic
pseudotrajectory of the inclusion, as in [benaim2005], Theorem 4.2. -/
@[main_result, cite benaim2005 "Theorem 4.2, asymptotic pseudotrajectories"
  (relation := specializes)]
theorem IsDifferentialInclusionPerturbedSolution.isAsymptoticPseudoTrajectory
    (h : IsDifferentialInclusionPerturbedSolution A x w) (hA : IsMarchaudDrift A)
    {R : ℝ} (hR : ∀ t ≥ 0, ‖x t‖ ≤ R) : IsDifferentialInclusionAPT A x :=
  ⟨h.uniformContinuousOn hA hR, fun T _ hε ↦
    (h.eventually_shadow_omegaLimit hA hR T hε).mono fun _ ⟨y, hy, _, ht⟩ ↦ ⟨y, hy, ht⟩⟩

@[deprecated (since := "2026-12-13")]
alias IsDifferentialInclusionPerturbedSolution.isDifferentialInclusionAPT :=
  IsDifferentialInclusionPerturbedSolution.isAsymptoticPseudoTrajectory

@[deprecated (since := "2026-12-13")]
alias IsDifferentialInclusionPerturbedSolution.exists_solution_through_omegaLimit :=
  IsDifferentialInclusionPerturbedSolution.omegaLimit_isWeaklyInvariant

end OptimizationDynamics
