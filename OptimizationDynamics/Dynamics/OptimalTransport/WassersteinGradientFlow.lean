/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MinimizingMovement.Limit
public import OptimizationDynamics.Geometry.Geodesic.Wasserstein
import OptimizationDynamics.Dynamics.OptimalTransport.Variational
import OptimizationDynamics.Foundations.MeasureTheory.Integral.WeakLowerSemicontinuity
import OptimizationDynamics.Foundations.Probability.Wasserstein.Weak
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Sequences.TimeMesh
public import OptimizationDynamics.Dynamics.OptimalTransport.JKO
import OptimizationDynamics.Dynamics.OptimalTransport.Potential
import OptimizationDynamics.Foundations.Probability.Wasserstein.TwoComplete

/-!
# Wasserstein Gradient Flows, Discharged JKO Continuum Limits, and Extended Metric EVIs

This module discharges the `23.14`–`23.16` existence, slope, convexity, and epigraph hypotheses
on `WassersteinTwoProbability o` over an arbitrary complete separable real inner-product space `H`:

1. **Discharged JKO continuum limits & Wasserstein gradient flows (`23.14`, `23.15`)**:
   - Derives `W₂`-lower semicontinuity and closed epigraphs from weak lower semicontinuity of
     nonnegative potential and interaction integrals (`V(x)` and `(1/2) ∬ W(x - y)`).
   - Derives `StrongGeodesicConvexOn univ κ` along `wassersteinTwoAnchoredGeodesicSpace o` for
     `κ`-strongly convex potentials (`0 ≤ κ`) and convex interaction kernels, as well as full
     `λ`-displacement convexity (`λ : ℝ` unrestricted) along `W₂` optimal interpolations.
   - Discharges the initial descending-slope hypothesis from an `L²(μ₀)` subgradient bound via
     Bochner Cauchy–Schwarz against optimal couplings.
   - Applies `Limit.lean` directly to construct continuum `IsMetricEVI` Wasserstein gradient flows
     and quantitative `O(√τ)` mesh convergence for actual `potentialJKOStep` JKO iterates.
2. **Extended-energy & general-curvature metric EVIs (`23.16`)**:
   - Formalizes `IsExtendedMetricEVI` on extended nonnegative energies `φ : Z → ℝ≥0∞` for arbitrary
     curvature `κ : ℝ`, proving `exp(-2κ(b - a))` contraction, uniqueness, energy dissipation for
     `κ ≥ 0`, and `exp(-2κ t)` convergence to minimizers for `κ > 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology AffineMap
open scoped ENNReal NNReal

namespace OptimizationDynamics

section ExtendedMetricEVI

variable {Z : Type*} [MetricSpace Z]

/-- An extended-energy metric trajectory satisfying the integrated EVI with unrestricted
curvature `κ : ℝ` on the effective finite-energy domain `{z | φ z < ∞}`. -/
structure IsExtendedMetricEVI (φ : Z → ℝ≥0∞) (κ : ℝ) (u : ℝ → Z) : Prop where
  continuousOn : ContinuousOn u (Ici 0)
  finite (t : ℝ) (ht : 0 ≤ t) : φ (u t) < ∞
  energyContinuousOn : ContinuousOn (fun t ↦ (φ (u t)).toReal) (Ici 0)
  evolution {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {z : Z} (hz : φ z < ∞) :
    (dist (u b) z ^ 2 - dist (u a) z ^ 2) / 2 ≤
      ∫ t in a..b, (φ z).toReal - (φ (u t)).toReal - κ / 2 * dist (u t) z ^ 2

/-- Any extended metric EVI trajectory restricts to a finite-domain `IsMetricEVI` trajectory. -/
theorem IsExtendedMetricEVI.toIsMetricEVI {φ : Z → ℝ≥0∞} {κ : ℝ} {u : ℝ → Z}
    (hu : IsExtendedMetricEVI φ κ u) :
    IsMetricEVI (fun z ↦ (φ z).toReal) {z | φ z < ∞} κ u where
  continuousOn := hu.continuousOn
  energyContinuousOn := hu.energyContinuousOn
  mem t ht := hu.finite t ht
  evolution ha hab _ hz := hu.evolution ha hab hz

/-- **Extended metric EVI contraction and uniqueness (`23.16`).**
For any curvature `κ : ℝ` (positive, zero, or negative) and extended energy `φ : Z → ℝ≥0∞`,
any two `IsExtendedMetricEVI` curves obey `dist (u b) (v b)² ≤ exp(-2κ(b - a)) dist (u a) (v a)²`,
and hence agree whenever `u 0 = v 0`. This differs from `[ambrosio2008]` by working directly
with the integral EVI formulation on `{z | φ z < ∞}` rather than upper gradients. -/
@[main_result, cite ambrosio2008 "Contraction and uniqueness of extended metric EVIs"
  (relation := adapted)]
theorem extended_metric_evi_contraction_and_uniqueness {φ : Z → ℝ≥0∞} {κ : ℝ} {u v : ℝ → Z}
    (hu : IsExtendedMetricEVI φ κ u) (hv : IsExtendedMetricEVI φ κ v) :
    (∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      dist (u b) (v b) ^ 2 ≤ Real.exp (-2 * κ * (b - a)) * dist (u a) (v a) ^ 2) ∧
    (u 0 = v 0 → ∀ t ≥ 0, u t = v t) := by
  have hcont {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      dist (u b) (v b) ^ 2 ≤ Real.exp (-2 * κ * (b - a)) * dist (u a) (v a) ^ 2 :=
    hu.toIsMetricEVI.exponential_contraction hv.toIsMetricEVI ha hab
  refine ⟨fun ha hab ↦ hcont ha hab, fun h0 t ht ↦ ?_⟩
  have hle := hcont le_rfl ht
  rw [h0, dist_self, zero_pow two_ne_zero, mul_zero] at hle
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

private lemma continuousOn_antitone_of_le_avg {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (havg : ∀ {a b : ℝ}, 0 ≤ a → a < b → (∫ s in a..b, g s) ≤ (b - a) * g a)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : g b ≤ g a := by
  by_contra hlt
  push Not at hlt
  let S : Set ℝ := {t ∈ Icc a b | g t ≤ g a}
  have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, le_rfl⟩
  have hS_ne : S.Nonempty := ⟨a, haS⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ ht ↦ ht.1.2⟩
  have hS_closed : IsClosed S := by
    have h1 : IsClosed (Ici (0 : ℝ) ∩ g ⁻¹' Iic (g a)) :=
      hg.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
    have h2 : S = Icc a b ∩ (Ici (0 : ℝ) ∩ g ⁻¹' Iic (g a)) := by
      ext t
      simp only [S, mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_Ici, mem_preimage, mem_Iic]
      exact ⟨fun ht ↦ ⟨ht.1, ⟨ha.trans ht.1.1, ht.2⟩⟩, fun ht ↦ ⟨ht.1, ht.2.2⟩⟩
    rw [h2]
    exact isClosed_Icc.inter h1
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_ge_a : 0 ≤ s₀ := ha.trans hs₀_mem.1.1
  have hs₀_lt_b : s₀ < b := by
    refine lt_of_le_of_ne hs₀_mem.1.2 fun h ↦ ?_
    have := hs₀_mem.2
    rw [h] at this
    linarith
  have hgt : ∀ t ∈ Ioc s₀ b, g s₀ < g t := by
    intro t ht
    by_contra hle
    push Not at hle
    have htS : t ∈ S := ⟨⟨hs₀_mem.1.1.trans ht.1.le, ht.2⟩, hle.trans hs₀_mem.2⟩
    exact absurd (le_csSup hS_bdd htS) (not_le_of_gt ht.1)
  have hle_const : ∀ t ∈ Icc s₀ b, g s₀ ≤ g t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt'
    · exact le_rfl
    · exact (hgt t ⟨hlt', ht.2⟩).le
  let m := (s₀ + b) / 2
  have hm : m ∈ Ioc s₀ b := ⟨by dsimp [m]; linarith [hs₀_lt_b], by dsimp [m]; linarith [hs₀_lt_b]⟩
  have hgm : g s₀ < g m := hgt _ hm
  have hg_cont : ContinuousWithinAt g (Icc s₀ b) m :=
    (hg _ (ha.trans (hs₀_mem.1.1.trans hm.1.le))).mono
      (fun _ ht ↦ ha.trans (hs₀_mem.1.1.trans ht.1))
  let ε : ℝ := (g m - g s₀) / 2
  have hε : 0 < ε := div_pos (sub_pos.mpr hgm) (by norm_num)
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp hg_cont ε hε
  let δ' := min δ ((b - s₀) / 4)
  have hδ' : 0 < δ' := lt_min hδ (by linarith)
  have hsub : Icc (m - δ' / 2) (m + δ' / 2) ⊆ Icc s₀ b := by
    intro t ht
    have h1 : δ' ≤ (b - s₀) / 4 := min_le_right _ _
    exact ⟨by dsimp [m] at ht ⊢; linarith [ht.1, h1],
      by dsimp [m] at ht ⊢; linarith [ht.2, h1]⟩
  have h1_le : s₀ ≤ m - δ' / 2 := by
    have := min_le_right δ ((b - s₀) / 4)
    dsimp [m]; linarith
  have h2_le : m - δ' / 2 ≤ m + δ' / 2 := by linarith
  have h3_le : m + δ' / 2 ≤ b := by
    have := min_le_right δ ((b - s₀) / 4)
    dsimp [m]; linarith
  have hI1 : IntervalIntegrable g volume s₀ (m - δ' / 2) :=
    (hg.mono fun _ ht ↦ hs₀_ge_a.trans ht.1).intervalIntegrable_of_Icc h1_le
  have hI2 : IntervalIntegrable g volume (m - δ' / 2) (m + δ' / 2) :=
    (hg.mono fun _ ht ↦ hs₀_ge_a.trans (h1_le.trans ht.1)).intervalIntegrable_of_Icc h2_le
  have hI3 : IntervalIntegrable g volume (m + δ' / 2) b :=
    (hg.mono fun _ ht ↦ hs₀_ge_a.trans (h1_le.trans (h2_le.trans ht.1))).intervalIntegrable_of_Icc
      h3_le
  have h1 : ((m - δ' / 2) - s₀) * g s₀ ≤ ∫ t in s₀..(m - δ' / 2), g t := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on h1_le intervalIntegrable_const hI1 fun t ht ↦
      hle_const t ⟨ht.1, ht.2.trans (hsub ⟨by linarith, by linarith⟩).2⟩
  have h3 : (b - (m + δ' / 2)) * g s₀ ≤ ∫ t in (m + δ' / 2)..b, g t := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on h3_le intervalIntegrable_const hI3 fun t ht ↦
      hle_const t ⟨le_trans (le_trans h1_le h2_le) ht.1, ht.2⟩
  have h2 : ((m + δ' / 2) - (m - δ' / 2)) * (g s₀ + ε) ≤
      ∫ t in (m - δ' / 2)..(m + δ' / 2), g t := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on h2_le intervalIntegrable_const hI2 fun t ht ↦ ?_
    have hdist : dist t m < δ := by
      rw [Real.dist_eq, abs_lt]
      have hdl : δ' ≤ δ := min_le_left _ _
      exact ⟨by linarith [ht.1, hdl], by linarith [ht.2, hdl]⟩
    have hv := hnear (hsub ht) hdist
    rw [Real.dist_eq] at hv
    dsimp [ε] at hv ⊢
    linarith [(abs_lt.mp hv).1]
  have hsplit : (∫ t in s₀..b, g t) =
      (∫ t in s₀..(m - δ' / 2), g t) + (∫ t in (m - δ' / 2)..(m + δ' / 2), g t) +
        (∫ t in (m + δ' / 2)..b, g t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hI1 hI2,
      intervalIntegral.integral_add_adjacent_intervals (hI1.trans hI2) hI3]
  have hstrict : (b - s₀) * g s₀ < ∫ t in s₀..b, g t := by
    rw [hsplit]
    have hexact : (b - s₀) * g s₀ + ((m + δ' / 2) - (m - δ' / 2)) * ε =
        ((m - δ' / 2) - s₀) * g s₀ + ((m + δ' / 2) - (m - δ' / 2)) * (g s₀ + ε) +
          (b - (m + δ' / 2)) * g s₀ := by ring
    have hpos_term : 0 < ((m + δ' / 2) - (m - δ' / 2)) * ε :=
      mul_pos (by linarith) hε
    linarith [h1, h2, h3, hexact, hpos_term]
  exact absurd (havg hs₀_ge_a hs₀_lt_b) (not_le_of_gt hstrict)

private lemma continuousOn_dist_apply {X : Type*} [TopologicalSpace X] {D : Set X}
    {f g : X → Z} (hf : ContinuousOn f D) (hg : ContinuousOn g D) :
    ContinuousOn (fun x ↦ dist (f x) (g x)) D :=
  fun x hx ↦ Filter.Tendsto.dist (hf x hx) (hg x hx)

/-- For nonnegative curvature `κ ≥ 0`, every `IsMetricEVI` flow dissipates energy
monotonically along `[0, ∞)`. -/
theorem IsMetricEVI.energy_antitone {φ : Z → ℝ} {S : Set Z} {κ : ℝ} {u : ℝ → Z}
    (hu : IsMetricEVI φ S κ u) (hκ : 0 ≤ κ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    φ (u b) ≤ φ (u a) := by
  refine continuousOn_antitone_of_le_avg hu.energyContinuousOn (fun {x y} hx hxy ↦ ?_) ha hab
  have hev := hu.evolution hx hxy.le (hu.mem x hx)
  have hI1 : IntervalIntegrable (fun t ↦ φ (u x) - φ (u t)) volume x y :=
    (ContinuousOn.mono (continuousOn_const.sub hu.energyContinuousOn)
      (fun _ ht ↦ hx.trans ht.1)).intervalIntegrable_of_Icc hxy.le
  have hI2 : IntervalIntegrable (fun t ↦ κ / 2 * dist (u t) (u x) ^ 2) volume x y :=
    (ContinuousOn.mono (continuousOn_const.mul
      ((continuousOn_dist_apply hu.continuousOn continuousOn_const).pow 2))
      (fun _ ht ↦ hx.trans ht.1)).intervalIntegrable_of_Icc hxy.le
  have hpen_nn : 0 ≤ ∫ t in x..y, κ / 2 * dist (u t) (u x) ^ 2 :=
    intervalIntegral.integral_nonneg hxy.le fun _ _ ↦ by positivity
  have hsub : 0 ≤ ∫ t in x..y, (φ (u x) - φ (u t)) := by
    rw [intervalIntegral.integral_sub hI1 hI2] at hev
    have hd_nonneg : 0 ≤ (dist (u y) (u x) ^ 2 - dist (u x) (u x) ^ 2) / 2 := by
      simp only [dist_self, zero_pow two_ne_zero, sub_zero]
      positivity
    linarith [hd_nonneg, hev, hpen_nn]
  have hIφ : IntervalIntegrable (fun t ↦ φ (u t)) volume x y :=
    (hu.energyContinuousOn.mono (fun _ ht ↦ hx.trans ht.1)).intervalIntegrable_of_Icc hxy.le
  rw [intervalIntegral.integral_sub intervalIntegrable_const hIφ,
    intervalIntegral.integral_const, smul_eq_mul] at hsub
  linarith

/-- If `φ` is `κ`-strongly geodesically convex in an anchored geodesic space `G` and `xStar ∈ S`
minimizes `φ` on `S`, then `xStar` obeys `(κ/2) dsq(xStar, z) ≤ φ z - φ xStar`,
so the constant trajectory at `xStar` satisfies `IsMetricEVI φ S κ`. -/
theorem isMetricEVI_const_of_isMinOn {G : AnchoredGeodesicSpace Z} {φ : Z → ℝ} {S : Set Z}
    {κ : ℝ} (hd : ∀ a b, G.dsq a b = dist a b ^ 2) (hS : G.InterpClosed S)
    (hφ : G.StrongGeodesicConvexOn S κ φ) {xStar : Z} (hxS : xStar ∈ S)
    (hmin : ∀ z ∈ S, φ xStar ≤ φ z) :
    IsMetricEVI φ S κ (fun _ ↦ xStar) where
  continuousOn := continuousOn_const
  energyContinuousOn := continuousOn_const
  mem _ _ := hxS
  evolution {a b} _ hab {z} hz := by
    have hcoerc : κ / 2 * dist xStar z ^ 2 ≤ φ z - φ xStar := by
      have hrate : ∀ t : ℝ, 0 < t → t ≤ 1 →
          (1 - t) * (κ / 2 * dist xStar z ^ 2) ≤ φ z - φ xStar := fun t ht ht1 ↦ by
        have hinterp := hS xStar hxS hz t ht.le ht1
        have hcvx := hφ xStar hxS hz t ht.le ht1
        have hm := hmin _ hinterp
        rw [hd] at hcvx
        have hmul : t * (1 - t) * (κ / 2 * dist xStar z ^ 2) ≤ t * (φ z - φ xStar) := by
          linarith [hm, hcvx]
        have hdiv := mul_le_mul_of_nonneg_right hmul (inv_pos.mpr ht).le
        have heq1 : t * (1 - t) * (κ / 2 * dist xStar z ^ 2) * t⁻¹ =
            (1 - t) * (κ / 2 * dist xStar z ^ 2) := by
          field_simp [ht.ne']
        have heq2 : t * (φ z - φ xStar) * t⁻¹ = φ z - φ xStar := by
          field_simp [ht.ne']
        linarith [hdiv, heq1, heq2]
      have ht_lim : Tendsto (fun t : ℝ ↦ (1 - t) * (κ / 2 * dist xStar z ^ 2))
          (𝓝[>] 0) (𝓝 (κ / 2 * dist xStar z ^ 2)) := by
        have h1 : Tendsto (fun t : ℝ ↦ (1 - t) * (κ / 2 * dist xStar z ^ 2))
            (𝓝 0) (𝓝 ((1 - 0) * (κ / 2 * dist xStar z ^ 2))) :=
          ((continuous_const.sub continuous_id).mul continuous_const).tendsto 0
        simpa using h1.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto ht_lim ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with t ht
      exact hrate t ht.1 ht.2.le
    rw [sub_self, zero_div, intervalIntegral.integral_const, smul_eq_mul]
    exact mul_nonneg (sub_nonneg.mpr hab) (by linarith [hcoerc])

end ExtendedMetricEVI

section HilbertWassersteinFlow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private lemma hilbert_line_norm_sq_eq (x y b : H) (t : ℝ) :
    ‖AffineMap.lineMap x y t - b‖ ^ 2 =
      (1 - t) * ‖x - b‖ ^ 2 + t * ‖y - b‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2 := by
  have hlin : AffineMap.lineMap x y t - b = (1 - t) • (x - b) + t • (y - b) := by
    rw [AffineMap.lineMap_apply_module]
    module
  rw [hlin, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  have hsub : 2 * inner ℝ (x - b) (y - b) = ‖x - b‖ ^ 2 + ‖y - b‖ ^ 2 - ‖x - y‖ ^ 2 := by
    have hxy : (x - b) - (y - b) = x - y := by abel
    have hn := norm_sub_sq_real (x - b) (y - b)
    rw [hxy] at hn
    linarith
  nlinarith [hsub]

private lemma isClosed_epigraph_of_lsc {Z : Type*} [TopologicalSpace Z] {φ : Z → ℝ}
    (hφ : LowerSemicontinuous φ) :
    IsClosed {p : Z × ℝ | p.1 ∈ (univ : Set Z) ∧ φ p.1 ≤ p.2} := by
  rw [← isOpen_compl_iff]
  have hcompl : ({p : Z × ℝ | p.1 ∈ (univ : Set Z) ∧ φ p.1 ≤ p.2})ᶜ =
      ⋃ q : ℚ, {z : Z | (q : ℝ) < φ z} ×ˢ {r : ℝ | r < (q : ℝ)} := by
    ext ⟨z, r⟩
    simp only [mem_compl_iff, mem_ofPred_eq, mem_univ, true_and, not_le, mem_iUnion, mem_prod]
    constructor
    · intro h
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      exact ⟨q, hq2, hq1⟩
    · rintro ⟨q, hq1, hq2⟩
      exact hq2.trans hq1
  rw [hcompl]
  exact isOpen_iUnion fun q ↦ (hφ.isOpen_preimage q).prod isOpen_Iio

private lemma lsc_real_of_lsc_ennreal {Z : Type*} [TopologicalSpace Z] {φ : Z → ℝ}
    (hnn : ∀ z, 0 ≤ φ z)
    (hLSC : LowerSemicontinuous (fun z ↦ ENNReal.ofReal (φ z))) :
    LowerSemicontinuous φ := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro r
  by_cases hr : r < 0
  · convert isOpen_univ (X := Z) using 1
    ext z
    simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
    exact hr.trans_le (hnn z)
  · have hr0 : 0 ≤ r := not_lt.mp hr
    convert hLSC.isOpen_preimage (ENNReal.ofReal r) using 1
    ext z
    simp only [mem_preimage, mem_Ioi]
    constructor
    · intro hz
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hr0 hz)).mpr hz
    · intro hz
      have hpos : 0 < φ z := by
        by_contra hle
        push Not at hle
        have h0 : ENNReal.ofReal (φ z) = 0 := ENNReal.ofReal_of_nonpos hle
        rw [h0] at hz
        exact not_lt_zero hz
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp hz

private lemma cauchy_schwarz_integral_le {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    {a b : Ω → ℝ} (ha0 : ∀ ω, 0 ≤ a ω) (hb0 : ∀ ω, 0 ≤ b ω)
    (ha_m : StronglyMeasurable a) (hb_m : StronglyMeasurable b)
    (ha2 : Integrable (fun ω ↦ a ω ^ 2) π) (hb2 : Integrable (fun ω ↦ b ω ^ 2) π) :
    Integrable (fun ω ↦ a ω * b ω) π ∧
      (∫ ω, a ω * b ω ∂π) ≤ √(∫ ω, a ω ^ 2 ∂π) * √(∫ ω, b ω ^ 2 ∂π) := by
  have hint : Integrable (fun ω ↦ a ω * b ω) π := by
    refine ((ha2.add hb2).mono' (ha_m.mul hb_m).aestronglyMeasurable ?_)
    refine .of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha0 ω) (hb0 ω))]
    change a ω * b ω ≤ a ω ^ 2 + b ω ^ 2
    nlinarith [sq_nonneg (a ω - b ω), mul_nonneg (ha0 ω) (hb0 ω)]
  refine ⟨hint, ?_⟩
  let A : ℝ := √(∫ ω, a ω ^ 2 ∂π)
  let B : ℝ := √(∫ ω, b ω ^ 2 ∂π)
  have hA_sq : A ^ 2 = ∫ ω, a ω ^ 2 ∂π :=
    Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (a ω))
  have hB_sq : B ^ 2 = ∫ ω, b ω ^ 2 ∂π :=
    Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (b ω))
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (∫ ω, a ω ^ 2 ∂π)) with hA0 | hApos
  · have ha2_zero : ∫ ω, a ω ^ 2 ∂π = 0 := by
      have : A = 0 := hA0.symm
      rw [← hA_sq, this, zero_pow two_ne_zero]
    have hae : ∀ᵐ ω ∂π, a ω ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (a ω)) ha2).mp ha2_zero
    have hzero : ∫ ω, a ω * b ω ∂π = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with ω hω
      exact mul_eq_zero.mpr (Or.inl (sq_eq_zero_iff.mp hω))
    rw [hzero, ← hA0]
    positivity
  · rcases eq_or_lt_of_le (Real.sqrt_nonneg (∫ ω, b ω ^ 2 ∂π)) with hB0 | hBpos
    · have hb2_zero : ∫ ω, b ω ^ 2 ∂π = 0 := by
        have : B = 0 := hB0.symm
        rw [← hB_sq, this, zero_pow two_ne_zero]
      have hae : ∀ᵐ ω ∂π, b ω ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (b ω)) hb2).mp hb2_zero
      have hzero : ∫ ω, a ω * b ω ∂π = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with ω hω
        exact mul_eq_zero.mpr (Or.inr (sq_eq_zero_iff.mp hω))
      rw [hzero, ← hB0]
      positivity
    · have hpt : ∀ ω, 2 * A * B * (a ω * b ω) ≤ A ^ 2 * b ω ^ 2 + B ^ 2 * a ω ^ 2 := fun ω ↦ by
        nlinarith [sq_nonneg (A * b ω - B * a ω)]
      have hint_main := integral_mono (hint.const_mul (2 * A * B))
        ((hb2.const_mul (A ^ 2)).add (ha2.const_mul (B ^ 2))) hpt
      change ∫ ω, 2 * A * B * (a ω * b ω) ∂π ≤
        ∫ ω, A ^ 2 * b ω ^ 2 + B ^ 2 * a ω ^ 2 ∂π at hint_main
      rw [integral_const_mul, integral_add (hb2.const_mul (A ^ 2)) (ha2.const_mul (B ^ 2)),
        integral_const_mul, integral_const_mul, ← hA_sq, ← hB_sq] at hint_main
      have hpos : 0 < 2 * A * B := mul_pos (mul_pos (by norm_num) hApos) hBpos
      nlinarith [hint_main, hpos]

omit [InnerProductSpace ℝ H] in
private lemma integrable_dist_sq_optimalPlan {o : H} (μ ν : WassersteinTwoProbability o) :
    Integrable (fun p : H × H ↦ dist p.1 p.2 ^ 2)
      (WassersteinTwoProbability.optimalPlan μ ν : Measure (H × H)) ∧
      (∫ p : H × H, dist p.1 p.2 ^ 2
        ∂(WassersteinTwoProbability.optimalPlan μ ν : Measure (H × H))) = dist μ ν ^ 2 := by
  let π := (WassersteinTwoProbability.optimalPlan μ ν : Measure (H × H))
  have hfin : (∫⁻ p : H × H, edist p.1 p.2 ^ 2 ∂π) < ∞ := by
    rw [WassersteinTwoProbability.optimalPlan_cost]
    exact wassersteinTwoCost_lt_top o μ.finiteMoment ν.finiteMoment
  have hi : Integrable (fun p : H × H ↦ dist p.1 p.2 ^ 2) π :=
    ⟨(by fun_prop : Measurable (fun p : H × H ↦ dist p.1 p.2 ^ 2)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
        (by simpa only [ENNReal.ofReal_pow dist_nonneg, ← edist_dist] using hfin)⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    (by fun_prop : Measurable (fun p : H × H ↦ dist p.1 p.2 ^ 2)).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_pow dist_nonneg, ← edist_dist]
  rw [WassersteinTwoProbability.optimalPlan_cost, ← WassersteinTwoProbability.dist_sq_eq_cost]

/-- **Unrestricted `λ`-displacement convexity of potentials (`23.15`, `23.16`).**
If `V : H → ℝ` is continuous, nonnegative, grows at most quadratically, and `V(x) - (κ/2)‖x - o‖²`
is convex for ANY `κ : ℝ` (positive, zero, or negative), then `μ ↦ ∫ V dμ` is `κ`-displacement
convex along `W₂` optimal coupling interpolations. This differs from `[ambrosio2008]` by stating
the inequality directly along `couplingInterpolation` of `optimalPlan` on an arbitrary Hilbert
space `H` without assuming uniqueness of optimal plans. -/
@[main_result, cite ambrosio2008 "McCann displacement convexity of lambda-convex potentials"
  (relation := adapted)]
theorem potential_mccann_geodesic_convex_of_lambda_convex (o : H) {V : H → ℝ} (hV : Continuous V)
    (hnonneg : ∀ x, 0 ≤ V x) (C : ℝ) (hbound : ∀ x, V x ≤ C * (1 + dist x o ^ 2))
    {κ : ℝ} (hconv : ConvexOn ℝ univ (fun x ↦ V x - κ / 2 * dist x o ^ 2))
    (μ ν : WassersteinTwoProbability o) (t : unitInterval) :
    (∫ x, V x ∂((WassersteinTwoProbability.couplingInterpolation μ ν
        (WassersteinTwoProbability.optimalPlan μ ν)
        (WassersteinTwoProbability.isCoupling_optimalPlan μ ν) t).toProbabilityMeasure :
          Measure H)) ≤
      (1 - (t : ℝ)) * (∫ x, V x ∂(μ.toProbabilityMeasure : Measure H)) +
        (t : ℝ) * (∫ x, V x ∂(ν.toProbabilityMeasure : Measure H)) -
        κ / 2 * (t : ℝ) * (1 - (t : ℝ)) * dist μ ν ^ 2 := by
  let π := (WassersteinTwoProbability.optimalPlan μ ν : Measure (H × H))
  have hπ := WassersteinTwoProbability.isCoupling_optimalPlan μ ν
  let γ := WassersteinTwoProbability.couplingInterpolation μ ν
    (WassersteinTwoProbability.optimalPlan μ ν) hπ t
  have hi_γ : Integrable V (γ.toProbabilityMeasure : Measure H) :=
    integrable_potential_of_quadratic_bound hV hnonneg C hbound γ
  have hi_μ : Integrable V (μ.toProbabilityMeasure : Measure H) :=
    integrable_potential_of_quadratic_bound hV hnonneg C hbound μ
  have hi_ν : Integrable V (ν.toProbabilityMeasure : Measure H) :=
    integrable_potential_of_quadratic_bound hV hnonneg C hbound ν
  obtain ⟨hi_d, hd_eq⟩ := integrable_dist_sq_optimalPlan μ ν
  have ha : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have hb : 0 ≤ (t : ℝ) := t.2.1
  have hm : Measurable (fun p : H × H ↦ AffineMap.lineMap p.1 p.2 (t : ℝ)) :=
    measurable_lineMap_pair (t : ℝ)
  have hi_line : Integrable (fun p : H × H ↦ V (AffineMap.lineMap p.1 p.2 (t : ℝ))) π :=
    (integrable_map_measure hi_γ.aestronglyMeasurable hm.aemeasurable).mp hi_γ
  have hi_fst : Integrable (fun p : H × H ↦ V p.1) π := by
    have h : Integrable V (π.map Prod.fst) := hπ.map_fst ▸ hi_μ
    exact (integrable_map_measure h.aestronglyMeasurable measurable_fst.aemeasurable).mp h
  have hi_snd : Integrable (fun p : H × H ↦ V p.2) π := by
    have h : Integrable V (π.map Prod.snd) := hπ.map_snd ▸ hi_ν
    exact (integrable_map_measure h.aestronglyMeasurable measurable_snd.aemeasurable).mp h
  have hpt : ∀ p : H × H, V (AffineMap.lineMap p.1 p.2 (t : ℝ)) ≤
      (1 - (t : ℝ)) * V p.1 + (t : ℝ) * V p.2 -
        κ / 2 * (t : ℝ) * (1 - (t : ℝ)) * dist p.1 p.2 ^ 2 :=
    fun p ↦ by
    have hc := hconv.2 (mem_univ p.1) (mem_univ p.2) ha hb (by ring)
    have hnorm := hilbert_line_norm_sq_eq p.1 p.2 o (t : ℝ)
    simp only [dist_eq_norm, smul_eq_mul, AffineMap.lineMap_apply_module] at hc hnorm ⊢
    have hh : κ / 2 * ‖(1 - (t : ℝ)) • p.1 + (t : ℝ) • p.2 - o‖ ^ 2 =
        (1 - (t : ℝ)) * (κ / 2 * ‖p.1 - o‖ ^ 2) + (t : ℝ) * (κ / 2 * ‖p.2 - o‖ ^ 2) -
          κ / 2 * (t : ℝ) * (1 - (t : ℝ)) * ‖p.1 - p.2‖ ^ 2 := by
      rw [hnorm]; ring
    linarith [hc, hh]
  have hsum_int : Integrable (fun p : H × H ↦ (1 - (t : ℝ)) * V p.1 + (t : ℝ) * V p.2) π :=
    (hi_fst.const_mul (1 - (t : ℝ))).add (hi_snd.const_mul (t : ℝ))
  have hint_pt := integral_mono hi_line
    (hsum_int.sub (hi_d.const_mul (κ / 2 * (t : ℝ) * (1 - (t : ℝ))))) hpt
  have hR : (∫ p : H × H, (1 - (t : ℝ)) * V p.1 + (t : ℝ) * V p.2 -
      κ / 2 * (t : ℝ) * (1 - (t : ℝ)) * dist p.1 p.2 ^ 2 ∂π) =
      (1 - (t : ℝ)) * (∫ p : H × H, V p.1 ∂π) + (t : ℝ) * (∫ p : H × H, V p.2 ∂π) -
        κ / 2 * (t : ℝ) * (1 - (t : ℝ)) * dist μ ν ^ 2 := by
    have hadd : (∫ p : H × H, (1 - (t : ℝ)) * V p.1 + (t : ℝ) * V p.2 ∂π) =
        (1 - (t : ℝ)) * (∫ p : H × H, V p.1 ∂π) + (t : ℝ) * (∫ p : H × H, V p.2 ∂π) := by
      have ha1 := integral_add (hi_fst.const_mul (1 - (t : ℝ))) (hi_snd.const_mul (t : ℝ))
      rw [integral_const_mul, integral_const_mul] at ha1
      exact ha1
    have hs1 := integral_sub hsum_int (hi_d.const_mul (κ / 2 * (t : ℝ) * (1 - (t : ℝ))))
    rw [integral_const_mul, hd_eq] at hs1
    linarith [hadd, hs1]
  dsimp only [Pi.sub_apply] at hint_pt
  have hL : (∫ p : H × H, V (AffineMap.lineMap p.1 p.2 (t : ℝ)) ∂π) =
      ∫ x, V x ∂(γ.toProbabilityMeasure : Measure H) := by
    change _ = ∫ x, V x ∂π.map (fun p : H × H ↦ AffineMap.lineMap p.1 p.2 (t : ℝ))
    rw [integral_map hm.aemeasurable hV.aestronglyMeasurable]
  have h1 : (∫ p : H × H, V p.1 ∂π) = ∫ x, V x ∂(μ.toProbabilityMeasure : Measure H) := by
    rw [← hπ.map_fst, integral_map measurable_fst.aemeasurable hV.aestronglyMeasurable]
  have h2 : (∫ p : H × H, V p.2 ∂π) = ∫ x, V x ∂(ν.toProbabilityMeasure : Measure H) := by
    rw [← hπ.map_snd, integral_map measurable_snd.aemeasurable hV.aestronglyMeasurable]
  dsimp only [γ] at hL
  rw [hL] at hint_pt
  rw [h1, h2] at hR
  linarith [hint_pt, hR]

omit [InnerProductSpace ℝ H] in
private lemma anchoredPlan_dist_sq_ge (o : H) (b μ ν : WassersteinTwoProbability o) :
    Integrable (fun p : H × H ↦ dist p.1 p.2 ^ 2)
      (WassersteinTwoProbability.anchoredPlan b μ ν : Measure (H × H)) ∧
      dist μ ν ^ 2 ≤ ∫ p : H × H, dist p.1 p.2 ^ 2
        ∂(WassersteinTwoProbability.anchoredPlan b μ ν : Measure (H × H)) := by
  let π := (WassersteinTwoProbability.anchoredPlan b μ ν : Measure (H × H))
  have hπ := WassersteinTwoProbability.isCoupling_anchoredPlan b μ ν
  have hpt : ∀ p : H × H, dist p.1 p.2 ^ 2 ≤ 2 * dist p.1 o ^ 2 + 2 * dist p.2 o ^ 2 := fun p ↦ by
    have htri := (sq_le_sq₀ dist_nonneg (by positivity)).mpr (dist_triangle p.1 o p.2)
    rw [dist_comm o p.2] at htri
    nlinarith [sq_nonneg (dist p.1 o - dist p.2 o), htri]
  have h1 : Integrable (fun x : H ↦ dist x o ^ 2) (μ.toProbabilityMeasure : Measure H) := by
    refine ⟨(by fun_prop : Measurable (fun x : H ↦ dist x o ^ 2)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr ?_⟩
    simpa only [ENNReal.ofReal_pow dist_nonneg, ← edist_dist] using μ.finiteMoment
  have h2 : Integrable (fun y : H ↦ dist y o ^ 2) (ν.toProbabilityMeasure : Measure H) := by
    refine ⟨(by fun_prop : Measurable (fun y : H ↦ dist y o ^ 2)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr ?_⟩
    simpa only [ENNReal.ofReal_pow dist_nonneg, ← edist_dist] using ν.finiteMoment
  have hi1 : Integrable (fun p : H × H ↦ dist p.1 o ^ 2) π := by
    have h : Integrable (fun x : H ↦ dist x o ^ 2) (π.map Prod.fst) := hπ.map_fst ▸ h1
    exact (integrable_map_measure h.aestronglyMeasurable measurable_fst.aemeasurable).mp h
  have hi2 : Integrable (fun p : H × H ↦ dist p.2 o ^ 2) π := by
    have h : Integrable (fun y : H ↦ dist y o ^ 2) (π.map Prod.snd) := hπ.map_snd ▸ h2
    exact (integrable_map_measure h.aestronglyMeasurable measurable_snd.aemeasurable).mp h
  have hi : Integrable (fun p : H × H ↦ dist p.1 p.2 ^ 2) π :=
    ((hi1.const_mul 2).add (hi2.const_mul 2)).mono'
      (by fun_prop : Measurable (fun p : H × H ↦ dist p.1 p.2 ^ 2)).aestronglyMeasurable
      (.of_forall fun p ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt p)
  refine ⟨hi, ?_⟩
  rw [WassersteinTwoProbability.dist_sq_eq_cost,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      (by fun_prop : Measurable (fun p : H × H ↦ dist p.1 p.2 ^ 2)).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_pow dist_nonneg, ← edist_dist]
  have hfin : (∫⁻ p : H × H, edist p.1 p.2 ^ 2 ∂π) < ∞ := by
    have hf := (hasFiniteIntegral_iff_ofReal (.of_forall fun p : H × H ↦
      sq_nonneg (dist p.1 p.2))).mp hi.hasFiniteIntegral
    simpa only [ENNReal.ofReal_pow dist_nonneg, ← edist_dist] using hf
  exact ENNReal.toReal_mono hfin.ne (wassersteinTwoCost_le_lintegral hπ)

/-- **Anchored `κ`-strong geodesic convexity of potentials (`23.15`, `23.16`).**
For any `0 ≤ κ`, if `V : H → ℝ` is continuous, nonnegative, quadratically bounded, and
`V(x) - (κ/2)‖x - o‖²` is convex, then `μ ↦ ∫ V dμ` satisfies `StrongGeodesicConvexOn univ κ`
along `wassersteinTwoAnchoredGeodesicSpace o`. This differs from `[ambrosio2008]` by proving
anchored `b`-interpolated geodesic convexity simultaneously for all base points `b ∈ P₂(H)`. -/
@[main_result, cite ambrosio2008 "Strong geodesic convexity of potential energy in anchored W2"
  (relation := adapted)]
theorem potential_strong_geodesic_convex_of_lambda_convex (o : H) {V : H → ℝ} (hV : Continuous V)
    (hnonneg : ∀ x, 0 ≤ V x) (C : ℝ) (hbound : ∀ x, V x ≤ C * (1 + dist x o ^ 2))
    {κ : ℝ} (hκ : 0 ≤ κ) (hconv : ConvexOn ℝ univ (fun x ↦ V x - κ / 2 * dist x o ^ 2)) :
    (wassersteinTwoAnchoredGeodesicSpace o).StrongGeodesicConvexOn univ κ
      (fun μ ↦ ∫ x, V x ∂(μ.toProbabilityMeasure : Measure H)) := by
  intro b μ _ ν _ t ht ht1
  have hproj : projIcc 0 1 zero_le_one t = ⟨t, ht, ht1⟩ := projIcc_of_mem zero_le_one ⟨ht, ht1⟩
  change ∫ x, V x ∂((WassersteinTwoProbability.anchoredInterpolation b μ ν
      (projIcc 0 1 zero_le_one t)).toProbabilityMeasure : Measure H) ≤
    (1 - t) * (∫ x, V x ∂(μ.toProbabilityMeasure : Measure H)) +
      t * (∫ x, V x ∂(ν.toProbabilityMeasure : Measure H)) -
      κ / 2 * t * (1 - t) * (wassersteinTwoAnchoredGeodesicSpace o).dsq μ ν
  rw [hproj, wassersteinTwoAnchoredGeodesicSpace_dsq]
  let t0 : unitInterval := ⟨t, ht, ht1⟩
  let π := (WassersteinTwoProbability.anchoredPlan b μ ν : Measure (H × H))
  have hπ := WassersteinTwoProbability.isCoupling_anchoredPlan b μ ν
  let γ := WassersteinTwoProbability.anchoredInterpolation b μ ν t0
  have hi_γ : Integrable V (γ.toProbabilityMeasure : Measure H) :=
    integrable_potential_of_quadratic_bound hV hnonneg C hbound γ
  have hi_μ : Integrable V (μ.toProbabilityMeasure : Measure H) :=
    integrable_potential_of_quadratic_bound hV hnonneg C hbound μ
  have hi_ν : Integrable V (ν.toProbabilityMeasure : Measure H) :=
    integrable_potential_of_quadratic_bound hV hnonneg C hbound ν
  obtain ⟨hi_d, hd_ge⟩ := anchoredPlan_dist_sq_ge o b μ ν
  have hm : Measurable (fun p : H × H ↦ AffineMap.lineMap p.1 p.2 t) := measurable_lineMap_pair t
  have hi_line : Integrable (fun p : H × H ↦ V (AffineMap.lineMap p.1 p.2 t)) π :=
    (integrable_map_measure hi_γ.aestronglyMeasurable hm.aemeasurable).mp hi_γ
  have hi_fst : Integrable (fun p : H × H ↦ V p.1) π := by
    have h : Integrable V (π.map Prod.fst) := hπ.map_fst ▸ hi_μ
    exact (integrable_map_measure h.aestronglyMeasurable measurable_fst.aemeasurable).mp h
  have hi_snd : Integrable (fun p : H × H ↦ V p.2) π := by
    have h : Integrable V (π.map Prod.snd) := hπ.map_snd ▸ hi_ν
    exact (integrable_map_measure h.aestronglyMeasurable measurable_snd.aemeasurable).mp h
  have hpt : ∀ p : H × H, V (AffineMap.lineMap p.1 p.2 t) ≤
      (1 - t) * V p.1 + t * V p.2 - κ / 2 * t * (1 - t) * dist p.1 p.2 ^ 2 := fun p ↦ by
    have hc := hconv.2 (mem_univ p.1) (mem_univ p.2) (sub_nonneg.mpr ht1) ht (by ring)
    have hnorm := hilbert_line_norm_sq_eq p.1 p.2 o t
    simp only [dist_eq_norm, smul_eq_mul, AffineMap.lineMap_apply_module] at hc hnorm ⊢
    have hh : κ / 2 * ‖(1 - t) • p.1 + t • p.2 - o‖ ^ 2 =
        (1 - t) * (κ / 2 * ‖p.1 - o‖ ^ 2) + t * (κ / 2 * ‖p.2 - o‖ ^ 2) -
          κ / 2 * t * (1 - t) * ‖p.1 - p.2‖ ^ 2 := by
      rw [hnorm]; ring
    linarith [hc, hh]
  have hsum_int : Integrable (fun p : H × H ↦ (1 - t) * V p.1 + t * V p.2) π :=
    (hi_fst.const_mul (1 - t)).add (hi_snd.const_mul t)
  have hint_pt := integral_mono hi_line (hsum_int.sub (hi_d.const_mul (κ / 2 * t * (1 - t)))) hpt
  have hR : (∫ p : H × H, (1 - t) * V p.1 + t * V p.2 -
      κ / 2 * t * (1 - t) * dist p.1 p.2 ^ 2 ∂π) =
      (1 - t) * (∫ p : H × H, V p.1 ∂π) + t * (∫ p : H × H, V p.2 ∂π) -
        κ / 2 * t * (1 - t) * ∫ p : H × H, dist p.1 p.2 ^ 2 ∂π := by
    have hadd : (∫ p : H × H, (1 - t) * V p.1 + t * V p.2 ∂π) =
        (1 - t) * (∫ p : H × H, V p.1 ∂π) + t * (∫ p : H × H, V p.2 ∂π) := by
      have ha1 := integral_add (hi_fst.const_mul (1 - t)) (hi_snd.const_mul t)
      rw [integral_const_mul, integral_const_mul] at ha1
      exact ha1
    have hs1 := integral_sub hsum_int (hi_d.const_mul (κ / 2 * t * (1 - t)))
    rw [integral_const_mul] at hs1
    linarith [hadd, hs1]
  dsimp only [Pi.sub_apply] at hint_pt
  have hL : (∫ p : H × H, V (AffineMap.lineMap p.1 p.2 t) ∂π) =
      ∫ x, V x ∂(γ.toProbabilityMeasure : Measure H) := by
    change _ = ∫ x, V x ∂π.map (fun p : H × H ↦ AffineMap.lineMap p.1 p.2 t)
    rw [integral_map hm.aemeasurable hV.aestronglyMeasurable]
  have h1 : (∫ p : H × H, V p.1 ∂π) = ∫ x, V x ∂(μ.toProbabilityMeasure : Measure H) := by
    rw [← hπ.map_fst, integral_map measurable_fst.aemeasurable hV.aestronglyMeasurable]
  have h2 : (∫ p : H × H, V p.2 ∂π) = ∫ x, V x ∂(ν.toProbabilityMeasure : Measure H) := by
    rw [← hπ.map_snd, integral_map measurable_snd.aemeasurable hV.aestronglyMeasurable]
  dsimp only [γ, t0] at hL
  have hcoef : 0 ≤ κ / 2 * t * (1 - t) :=
    mul_nonneg (mul_nonneg (by positivity) ht) (sub_nonneg.mpr ht1)
  have hpen := mul_le_mul_of_nonneg_left hd_ge hcoef
  rw [hL] at hint_pt
  rw [h1, h2] at hR
  linarith [hint_pt, hR, hpen]

private lemma potential_initial_slope_le (o : H) {V : H → ℝ} (hV : Continuous V)
    (hnonneg : ∀ x, 0 ≤ V x) (C : ℝ) (hbound : ∀ x, V x ≤ C * (1 + dist x o ^ 2))
    {g : H → H} (hg_sub : ∀ x y, V x - V y ≤ inner ℝ (g x) (x - y))
    {μ₀ : WassersteinTwoProbability o} (hg_m : StronglyMeasurable g)
    (hg_lp2 : MemLp g 2 (μ₀.toProbabilityMeasure : Measure H))
    (z : WassersteinTwoProbability o) :
    (∫ x, V x ∂(μ₀.toProbabilityMeasure : Measure H)) -
        (∫ x, V x ∂(z.toProbabilityMeasure : Measure H)) ≤
      √(∫ x, ‖g x‖ ^ 2 ∂(μ₀.toProbabilityMeasure : Measure H)) * dist μ₀ z := by
  let π := (WassersteinTwoProbability.optimalPlan μ₀ z : Measure (H × H))
  have hπ := WassersteinTwoProbability.isCoupling_optimalPlan μ₀ z
  have hi_0 := integrable_potential_of_quadratic_bound hV hnonneg C hbound μ₀
  have hi_z := integrable_potential_of_quadratic_bound hV hnonneg C hbound z
  have hi_fst : Integrable (fun p : H × H ↦ V p.1) π := by
    have h : Integrable V (π.map Prod.fst) := hπ.map_fst ▸ hi_0
    exact (integrable_map_measure h.aestronglyMeasurable measurable_fst.aemeasurable).mp h
  have hi_snd : Integrable (fun p : H × H ↦ V p.2) π := by
    have h : Integrable V (π.map Prod.snd) := hπ.map_snd ▸ hi_z
    exact (integrable_map_measure h.aestronglyMeasurable measurable_snd.aemeasurable).mp h
  have hg2 : Integrable (fun x : H ↦ ‖g x‖ ^ 2) (μ₀.toProbabilityMeasure : Measure H) :=
    hg_lp2.norm.integrable_sq
  have hi_g2 : Integrable (fun p : H × H ↦ ‖g p.1‖ ^ 2) π := by
    have h : Integrable (fun x : H ↦ ‖g x‖ ^ 2) (π.map Prod.fst) := hπ.map_fst ▸ hg2
    exact (integrable_map_measure h.aestronglyMeasurable measurable_fst.aemeasurable).mp h
  obtain ⟨hi_d2, hd_eq⟩ := integrable_dist_sq_optimalPlan μ₀ z
  obtain ⟨hi_cs, hcs⟩ := cauchy_schwarz_integral_le π (a := fun p : H × H ↦ ‖g p.1‖)
    (b := fun p : H × H ↦ dist p.1 p.2) (fun _ ↦ norm_nonneg _) (fun _ ↦ dist_nonneg)
    ((hg_m.comp_measurable measurable_fst).norm) (by fun_prop) hi_g2 hi_d2
  have hpt : ∀ p : H × H, V p.1 - V p.2 ≤ ‖g p.1‖ * dist p.1 p.2 := fun p ↦
    (hg_sub p.1 p.2).trans ((real_inner_le_norm _ _).trans (by rw [dist_eq_norm]))
  have hint := integral_mono (hi_fst.sub hi_snd) hi_cs hpt
  dsimp only [Pi.sub_apply] at hint
  rw [integral_sub hi_fst hi_snd] at hint
  have h1 : (∫ p : H × H, V p.1 ∂π) = ∫ x, V x ∂(μ₀.toProbabilityMeasure : Measure H) := by
    rw [← hπ.map_fst, integral_map measurable_fst.aemeasurable hV.aestronglyMeasurable]
  have h2 : (∫ p : H × H, V p.2 ∂π) = ∫ x, V x ∂(z.toProbabilityMeasure : Measure H) := by
    rw [← hπ.map_snd, integral_map measurable_snd.aemeasurable hV.aestronglyMeasurable]
  have hg_eq : (∫ p : H × H, ‖g p.1‖ ^ 2 ∂π) =
      ∫ x, ‖g x‖ ^ 2 ∂(μ₀.toProbabilityMeasure : Measure H) := by
    have hm2 : AEStronglyMeasurable (fun x : H ↦ ‖g x‖ ^ 2)
        (μ₀.toProbabilityMeasure : Measure H) :=
      ((continuous_pow 2).comp_stronglyMeasurable hg_m.norm).aestronglyMeasurable
    rw [← hπ.map_fst]
    exact (integral_map measurable_fst.aemeasurable (hπ.map_fst ▸ hm2)
      (f := fun x : H ↦ ‖g x‖ ^ 2)).symm
  rw [hg_eq, hd_eq, Real.sqrt_sq dist_nonneg] at hcs
  linarith [hint, h1, h2, hcs]

omit [InnerProductSpace ℝ H] in
private lemma lowerSemicontinuous_potential_w2 (o : H) {V : H → ℝ} (hV : Continuous V)
    (hnonneg : ∀ x, 0 ≤ V x) (C : ℝ) (hbound : ∀ x, V x ≤ C * (1 + dist x o ^ 2)) :
    LowerSemicontinuous (fun μ : WassersteinTwoProbability o ↦
      ∫ x, V x ∂(μ.toProbabilityMeasure : Measure H)) := by
  refine lsc_real_of_lsc_ennreal (fun μ ↦ integral_nonneg hnonneg) ?_
  have hL := (lowerSemicontinuous_lintegral_probability
    ((ENNReal.continuous_ofReal.comp hV).lowerSemicontinuous)).comp
    (WassersteinTwoProbability.continuous_toProbabilityMeasure o)
  dsimp only [Function.comp_def] at hL
  have heq : (fun μ : WassersteinTwoProbability o ↦
      ∫⁻ x, ENNReal.ofReal (V x) ∂(μ.toProbabilityMeasure : Measure H)) =
      fun μ ↦ ENNReal.ofReal (∫ x, V x ∂(μ.toProbabilityMeasure : Measure H)) :=
    funext fun μ ↦ (ofReal_integral_eq_lintegral_ofReal
      (integrable_potential_of_quadratic_bound hV hnonneg C hbound μ)
      (.of_forall hnonneg)).symm
  rwa [heq] at hL

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private theorem convexOn_of_lambda_convex (o : H) {V : H → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hconv : ConvexOn ℝ univ (fun x ↦ V x - κ / 2 * dist x o ^ 2)) :
    ConvexOn ℝ univ V := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hconv.2 hx hy ha hb hab
  have hsq : dist (a • x + b • y) o ^ 2 =
      a * dist x o ^ 2 + b * dist y o ^ 2 - a * b * dist x y ^ 2 := by
    have hlin : AffineMap.lineMap x y b = a • x + b • y := by
      rw [AffineMap.lineMap_apply_module, show a = 1 - b by linarith]
    have := hilbert_line_norm_sq_eq x y o b
    rw [hlin, show 1 - b = a by linarith, mul_comm b a] at this
    simpa only [dist_eq_norm] using this
  have hn : 0 ≤ κ / 2 * (a * b * dist x y ^ 2) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
  have hh : κ / 2 * dist (a • x + b • y) o ^ 2 =
      a * (κ / 2 * dist x o ^ 2) + b * (κ / 2 * dist y o ^ 2) -
        κ / 2 * (a * b * dist x y ^ 2) := by
    rw [hsq]; ring
  dsimp only at h1
  simp only [smul_eq_mul] at h1 ⊢
  linarith [h1, hh, hn]

/-- **Discharged JKO limit & `EVI_κ` gradient flow for potentials (`23.14`–`23.15`).**
In an arbitrary complete separable real inner-product space `H`, for any continuous nonnegative
`κ`-strongly convex potential `V : H → ℝ` (`0 ≤ κ`, `V x ≤ C (1 + ‖x - o‖²)`) and any initial law
`μ₀ ∈ P₂(H)` admitting an `L²(μ₀)` subgradient `g`:
1. All `Limit.lean` energy, epigraph, convexity, and initial-slope assumptions are discharged;
2. The actual `potentialJKOStep` JKO iterates converge at rate `O(√τ)` to a continuum limit
   (`[jordan1998]`);
3. `U := minimizingMovementLimit step μ₀` is an `IsMetricEVI φ univ κ U` gradient flow starting
   at `U 0 = μ₀` with monotone energy. This differs from `[ambrosio2008]` by pairing the explicit
   affine-pushforward `potentialJKOStep` with anchored Hilbert geodesics and `L²` subgradients. -/
@[main_result, cite ambrosio2008 "Hilbert Wasserstein potential gradient flow via EVI"
  (relation := adapted)]
theorem exists_wasserstein_potential_gradient_flow (o : H) {V : H → ℝ} (hV : Continuous V)
    (hnonneg : ∀ x, 0 ≤ V x) (C : ℝ) (hbound : ∀ x, V x ≤ C * (1 + dist x o ^ 2))
    {κ : ℝ} (hκ : 0 ≤ κ) (hconv : ConvexOn ℝ univ (fun x ↦ V x - κ / 2 * dist x o ^ 2))
    {g : H → H} (hg_sub : ∀ x y, V x - V y ≤ inner ℝ (g x) (x - y))
    (μ₀ : WassersteinTwoProbability o) (hg_m : StronglyMeasurable g)
    (hg_lp2 : MemLp g 2 (μ₀.toProbabilityMeasure : Measure H)) :
    let φ : WassersteinTwoProbability o → ℝ := fun μ ↦
      ∫ x, V x ∂(μ.toProbabilityMeasure : Measure H)
    ∃ (step : ℝ → WassersteinTwoProbability o → WassersteinTwoProbability o),
      (∀ {τ : ℝ}, 0 < τ → ∀ (μ : WassersteinTwoProbability o),
        IsJKOStep o τ (fun ρ ↦ ∫ x, V x ∂ρ)
          (μ.toProbabilityMeasure : Measure H) ((step τ μ).toProbabilityMeasure : Measure H)) ∧
      let U := minimizingMovementLimit step μ₀
      let M : ℝ := √(∫ x, ‖g x‖ ^ 2 ∂(μ₀.toProbabilityMeasure : Measure H))
      U 0 = μ₀ ∧ IsMetricEVI φ univ κ U ∧
        (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → φ (U b) ≤ φ (U a)) ∧
        (∀ {τ : ℝ}, 0 < τ → ∀ (n : ℕ), 0 < n →
          ∃ p : WassersteinTwoProbability o,
            Tendsto (fun m : ℕ ↦ (step ((n : ℝ) * τ / ((m : ℝ) + 1)))^[m + 1] μ₀)
              atTop (𝓝 p) ∧
            dist ((step τ)^[n] μ₀) p ^ 2 ≤ M ^ 2 * ((n : ℝ) * τ ^ 2)) := by
  intro φ
  have hcvx0 := convexOn_of_lambda_convex o hκ hconv
  let step : ℝ → WassersteinTwoProbability o → WassersteinTwoProbability o :=
    fun τ μ ↦ if hτ : 0 < τ then potentialJKOStep hV hcvx0 hτ μ else μ
  refine ⟨step, fun {τ} hτ μ ↦ ?_, ?_⟩
  · have heq : step τ μ = potentialJKOStep hV hcvx0 hτ μ := dite_eq_left hτ
    rw [heq]
    exact isJKOStep_potentialJKOStep hV hcvx0 hnonneg C hbound hτ μ
  intro U M
  have hS : (wassersteinTwoAnchoredGeodesicSpace o).InterpClosed (univ : Set _) :=
    fun _ _ _ _ _ _ _ _ ↦ mem_univ _
  have hφ : (wassersteinTwoAnchoredGeodesicSpace o).StrongGeodesicConvexOn univ κ φ :=
    potential_strong_geodesic_convex_of_lambda_convex o hV hnonneg C hbound hκ hconv
  have hφ0 : (wassersteinTwoAnchoredGeodesicSpace o).StrongGeodesicConvexOn univ 0 φ := by
    intro b y hy z hz r hr hr'
    have hn : 0 ≤ κ / 2 * r * (1 - r) * (wassersteinTwoAnchoredGeodesicSpace o).dsq y z :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hr) (sub_nonneg.mpr hr'))
        ((wassersteinTwoAnchoredGeodesicSpace o).dsq_nonneg y z)
    simpa only [zero_div, zero_mul, sub_zero] using (hφ b hy hz r hr hr').trans (sub_le_self _ hn)
  have hepi : IsClosed {p : WassersteinTwoProbability o × ℝ | p.1 ∈ univ ∧ φ p.1 ≤ p.2} :=
    isClosed_epigraph_of_lsc (lowerSemicontinuous_potential_w2 o hV hnonneg C hbound)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hs : ∀ z ∈ (univ : Set (WassersteinTwoProbability o)), φ μ₀ - φ z ≤ M * dist μ₀ z :=
    fun z _ ↦ potential_initial_slope_le o hV hnonneg C hbound hg_sub hg_m hg_lp2 z
  have hstep : ∀ τ > 0, ∀ z, IsMinimizingMovementStep φ univ τ z (step τ z) := by
    intro τ hτ z
    have heq : step τ z = potentialJKOStep hV hcvx0 hτ z := dite_eq_left hτ
    rw [heq]
    exact (isJKOStep_potentialJKOStep hV hcvx0 hnonneg C hbound hτ z).isMinimizingMovementStep
  have hEVI : IsMetricEVI φ univ κ U :=
    minimizingMovement_limit_isEVI (wassersteinTwoAnchoredGeodesicSpace_dsq o) hS isClosed_univ
      hepi hκ hφ (mem_univ μ₀) hM hs hstep
  refine ⟨minimizingMovementLimit_zero _ _, hEVI,
    fun ha hab ↦ hEVI.energy_antitone hκ ha hab, ?_⟩
  intro τ hτ n hn
  let t : ℝ := (n : ℝ) * τ
  have ht : 0 < t := mul_pos (Nat.cast_pos.mpr hn) hτ
  have hm := minimizingMovement_convergence (wassersteinTwoAnchoredGeodesicSpace_dsq o)
    hS isClosed_univ hφ0 (mem_univ μ₀) hM hs ht
    (fun m z ↦ hstep (uniformTimeStep t m) (uniformTimeStep_pos ht m) z)
  obtain ⟨p, _, hp⟩ := hm
  refine ⟨p, hp, ?_⟩
  have hDlim : Tendsto (fun m : ℕ ↦
      dist ((step τ)^[n] μ₀) ((step (uniformTimeStep t m))^[m + 1] μ₀) ^ 2)
      atTop (𝓝 (dist ((step τ)^[n] μ₀) p ^ 2)) :=
    (tendsto_const_nhds.dist hp).pow 2
  have hRlim : Tendsto (fun m : ℕ ↦ M ^ 2 * ((n : ℝ) * τ ^ 2 + t * uniformTimeStep t m))
      atTop (𝓝 (M ^ 2 * ((n : ℝ) * τ ^ 2))) := by
    have hdt : Tendsto (uniformTimeStep t) atTop (𝓝 0) := tendsto_uniformTimeStep t
    simpa only [mul_zero, add_zero] using
      ((hdt.const_mul t).const_add ((n : ℝ) * τ ^ 2)).const_mul (M ^ 2)
  refine le_of_tendsto_of_tendsto' hDlim hRlim fun m ↦ ?_
  have hh := minimizingMovement_meshComparison (wassersteinTwoAnchoredGeodesicSpace_dsq o)
    hS hφ0 hτ (uniformTimeStep_pos ht m) (hstep τ hτ)
    (hstep (uniformTimeStep t m) (uniformTimeStep_pos ht m)) (mem_univ μ₀) hM hs n (m + 1)
  have hm1 : ((m : ℝ) + 1) * uniformTimeStep t m = t := mul_uniformTimeStep t m
  have hmsq : ((m : ℝ) + 1) * uniformTimeStep t m ^ 2 = t * uniformTimeStep t m := by
    rw [pow_two, ← mul_assoc, hm1]
  have hdiff : ((n : ℝ) * τ - ((m : ℝ) + 1) * uniformTimeStep t m) = 0 := by
    rw [hm1]; dsimp [t]; ring
  simpa only [hdiff, zero_pow two_ne_zero, zero_add, Nat.cast_add, Nat.cast_one, hmsq] using hh

section InteractionEnergy

/-- The quadratic interaction energy `𝒲(μ) = (1/2) ∬ W(x - y) dμ(x) dμ(y)` on `P₂(H)`. -/
def interactionEnergy (W : H → ℝ) (o : H) (μ : WassersteinTwoProbability o) : ℝ :=
  (1 / 2 : ℝ) * ∫ p : H × H, W (p.1 - p.2)
    ∂((μ.toProbabilityMeasure : Measure H).prod (μ.toProbabilityMeasure : Measure H))

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma integrable_interactionEnergy {o : H} {W : H → ℝ} (hW : Continuous W)
    (hnonneg : ∀ u, 0 ≤ W u) (C : ℝ) (hbound : ∀ u, W u ≤ C * (1 + ‖u‖ ^ 2))
    (μ : WassersteinTwoProbability o) :
    Integrable (fun p : H × H ↦ W (p.1 - p.2))
      ((μ.toProbabilityMeasure : Measure H).prod (μ.toProbabilityMeasure : Measure H)) := by
  let m := (μ.toProbabilityMeasure : Measure H)
  have h1 : Integrable (fun x : H ↦ dist x o ^ 2) m := by
    refine ⟨(by fun_prop : Measurable (fun x : H ↦ dist x o ^ 2)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr ?_⟩
    simpa only [ENNReal.ofReal_pow dist_nonneg, ← edist_dist] using μ.finiteMoment
  have hC : 0 ≤ C := by
    have := (hnonneg 0).trans (hbound 0)
    simpa using this
  have hi_maj : Integrable (fun p : H × H ↦
      C * (1 + 2 * dist p.1 o ^ 2 + 2 * dist p.2 o ^ 2)) (m.prod m) := by
    have hmf : Measure.map Prod.fst (m.prod m) = m := by
      simp [Measure.map_fst_prod]
    have hms : Measure.map Prod.snd (m.prod m) = m := by
      simp [Measure.map_snd_prod]
    have hf : Integrable (fun p : H × H ↦ dist p.1 o ^ 2) (m.prod m) := by
      have h1' : Integrable (fun x : H ↦ dist x o ^ 2) (Measure.map Prod.fst (m.prod m)) := by
        rwa [hmf]
      exact (integrable_map_measure h1'.aestronglyMeasurable measurable_fst.aemeasurable).mp h1'
    have hs : Integrable (fun p : H × H ↦ dist p.2 o ^ 2) (m.prod m) := by
      have h1' : Integrable (fun x : H ↦ dist x o ^ 2) (Measure.map Prod.snd (m.prod m)) := by
        rwa [hms]
      exact (integrable_map_measure h1'.aestronglyMeasurable measurable_snd.aemeasurable).mp h1'
    exact ((integrable_const (1 : ℝ)).add (hf.const_mul 2)).add (hs.const_mul 2) |>.const_mul C
  refine hi_maj.mono' ((hW.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable) ?_
  refine .of_forall fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)]
  have hsq : ‖p.1 - p.2‖ ^ 2 ≤ 2 * dist p.1 o ^ 2 + 2 * dist p.2 o ^ 2 := by
    have htri : ‖p.1 - p.2‖ ≤ dist p.1 o + dist p.2 o := by
      simpa only [dist_eq_norm, norm_sub_rev o p.2] using dist_triangle p.1 o p.2
    have hsq0 : ‖p.1 - p.2‖ ^ 2 ≤ (dist p.1 o + dist p.2 o) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg (p.1 - p.2)) (add_nonneg dist_nonneg dist_nonneg)).mpr htri
    nlinarith [sq_nonneg (dist p.1 o - dist p.2 o), hsq0]
  exact (hbound _).trans (mul_le_mul_of_nonneg_left (by linarith) hC)

omit [InnerProductSpace ℝ H] in
private lemma continuous_prod_wassersteinTwo (o : H) :
    Continuous (fun μ : WassersteinTwoProbability o ↦
      ((μ.toProbabilityMeasure : Measure H).prod
        (μ.toProbabilityMeasure : Measure H)).toProbabilityMeasure) := by
  rw [continuous_iff_seqContinuous]
  intro u μ hu
  refine ProbabilityMeasure.tendsto_of_wassersteinOneEDist ?_
  have hbound (n : ℕ) : wassersteinOneEDist
      ((u n).toProbabilityMeasure.toMeasure.prod (u n).toProbabilityMeasure.toMeasure)
      (μ.toProbabilityMeasure.toMeasure.prod μ.toProbabilityMeasure.toMeasure) ≤
      2 * edist (u n) μ := by
    let π := (WassersteinTwoProbability.optimalPlan (u n) μ : Measure (H × H))
    have hπ := WassersteinTwoProbability.isCoupling_optimalPlan (u n) μ
    let f : (H × H) × (H × H) → (H × H) × (H × H) :=
      fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
    have hf : Measurable f := by fun_prop
    let Γ := (π.prod π).map f
    have hΓ : IsCoupling Γ
        ((u n).toProbabilityMeasure.toMeasure.prod (u n).toProbabilityMeasure.toMeasure)
        (μ.toProbabilityMeasure.toMeasure.prod μ.toProbabilityMeasure.toMeasure) := by
      constructor
      · rw [Measure.map_map measurable_fst hf]
        change (π.prod π).map (Prod.map Prod.fst Prod.fst) = _
        rw [← Measure.map_prod_map π π measurable_fst measurable_fst, hπ.map_fst]
      · rw [Measure.map_map measurable_snd hf]
        change (π.prod π).map (Prod.map Prod.snd Prod.snd) = _
        rw [← Measure.map_prod_map π π measurable_snd measurable_snd, hπ.map_snd]
    calc wassersteinOneEDist _ _
        ≤ ∫⁻ z, edist z.1 z.2 ∂Γ := wassersteinOneEDist_le_lintegral hΓ
      _ = ∫⁻ q : (H × H) × (H × H), edist (q.1.1, q.2.1) (q.1.2, q.2.2) ∂(π.prod π) := by
          rw [lintegral_map (by fun_prop) hf]
      _ ≤ ∫⁻ q : (H × H) × (H × H), (edist q.1.1 q.1.2 + edist q.2.1 q.2.2) ∂(π.prod π) := by
          refine lintegral_mono fun q ↦ ?_
          change max (edist q.1.1 q.1.2) (edist q.2.1 q.2.2) ≤ _
          exact max_le (le_self_add) (le_add_self)
      _ = (∫⁻ q, edist q.1.1 q.1.2 ∂(π.prod π)) + (∫⁻ q, edist q.2.1 q.2.2 ∂(π.prod π)) := by
          rw [lintegral_add_left (by fun_prop)]
      _ = 2 * (∫⁻ p : H × H, edist p.1 p.2 ∂π) := by
          have h1 : (∫⁻ q : (H × H) × (H × H), edist q.1.1 q.1.2 ∂(π.prod π)) =
              ∫⁻ p : H × H, edist p.1 p.2 ∂π := by
            trans ∫⁻ p : H × H, edist p.1 p.2 ∂((π.prod π).map Prod.fst)
            · exact (lintegral_map (f := fun p : H × H ↦ edist p.1 p.2)
                (by fun_prop) measurable_fst).symm
            · simp [Measure.map_fst_prod]
          have h2 : (∫⁻ q : (H × H) × (H × H), edist q.2.1 q.2.2 ∂(π.prod π)) =
              ∫⁻ p : H × H, edist p.1 p.2 ∂π := by
            trans ∫⁻ p : H × H, edist p.1 p.2 ∂((π.prod π).map Prod.snd)
            · exact (lintegral_map (f := fun p : H × H ↦ edist p.1 p.2)
                (by fun_prop) measurable_snd).symm
            · simp [Measure.map_snd_prod]
          rw [h1, h2, two_mul]
      _ ≤ 2 * (∫⁻ p : H × H, edist p.1 p.2 ^ 2 ∂π) ^ (1 / 2 : ℝ) := by
          exact mul_le_mul_of_nonneg_left
            (lintegral_edist_le_root_sq π Prod.fst Prod.snd
              (by fun_prop : Measurable (fun p : H × H ↦ dist p.1 p.2)).aestronglyMeasurable)
            (by positivity)
      _ = 2 * edist (u n) μ := by
          rw [WassersteinTwoProbability.optimalPlan_cost]
          rfl
  have hlim : Tendsto (fun n ↦ (2 : ℝ≥0∞) * edist (u n) μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      ((tendsto_iff_edist_tendsto_0.mp hu)) (Or.inr (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) hbound

omit [InnerProductSpace ℝ H] in
private lemma lowerSemicontinuous_interactionEnergy (o : H) {W : H → ℝ} (hW : Continuous W)
    (hnonneg : ∀ u, 0 ≤ W u) (C : ℝ) (hbound : ∀ u, W u ≤ C * (1 + ‖u‖ ^ 2)) :
    LowerSemicontinuous (interactionEnergy W o) := by
  refine lsc_real_of_lsc_ennreal
    (fun μ ↦ mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ hnonneg _)) ?_
  have hC_lsc : LowerSemicontinuous (fun p : H × H ↦ ENNReal.ofReal (W (p.1 - p.2))) :=
    (ENNReal.continuous_ofReal.comp
      (hW.comp (continuous_fst.sub continuous_snd))).lowerSemicontinuous
  have hL :=
    (lowerSemicontinuous_lintegral_probability hC_lsc).comp (continuous_prod_wassersteinTwo o)
  dsimp only [Function.comp_def] at hL
  have hm := ENNReal.continuous_const_mul (a := ENNReal.ofReal (1 / 2)) ENNReal.ofReal_ne_top
  have hL2 := hm.comp_lowerSemicontinuous hL
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (by positivity))
  have hL2' : LowerSemicontinuous (fun μ : WassersteinTwoProbability o ↦
      ENNReal.ofReal (1 / 2) * ∫⁻ x, ENNReal.ofReal (W (x.1 - x.2))
        ∂((μ.toProbabilityMeasure : Measure H).prod (μ.toProbabilityMeasure : Measure H))) :=
    hL2
  have heq : (fun μ : WassersteinTwoProbability o ↦
      ENNReal.ofReal (1 / 2) * ∫⁻ x, ENNReal.ofReal (W (x.1 - x.2))
        ∂((μ.toProbabilityMeasure : Measure H).prod (μ.toProbabilityMeasure : Measure H))) =
      fun μ ↦ ENNReal.ofReal (interactionEnergy W o μ) := funext fun μ ↦ by
    dsimp [interactionEnergy]
    rw [ENNReal.ofReal_mul (by norm_num),
      ofReal_integral_eq_lintegral_ofReal (integrable_interactionEnergy hW hnonneg C hbound μ)
        (.of_forall fun _ ↦ hnonneg _)]
  rwa [heq] at hL2'

/-- **Anchored geodesic convexity of quadratic interaction energies (`23.15`, `23.16`).**
For any continuous nonnegative convex interaction kernel `W : H → ℝ` with quadratic growth,
`interactionEnergy W o` is geodesically convex (`StrongGeodesicConvexOn univ 0`) along
`wassersteinTwoAnchoredGeodesicSpace o`. This differs from `[ambrosio2008]` by establishing
convexity along the product of anchored couplings for every base measure `b ∈ P₂(H)`. -/
@[main_result, cite ambrosio2008 "Displacement convexity of interaction energy in anchored W2"
  (relation := adapted)]
theorem interaction_strong_geodesic_convex (o : H) {W : H → ℝ} (hW : Continuous W)
    (hnonneg : ∀ u, 0 ≤ W u) (C : ℝ) (hbound : ∀ u, W u ≤ C * (1 + ‖u‖ ^ 2))
    (hconv : ConvexOn ℝ univ W) :
    (wassersteinTwoAnchoredGeodesicSpace o).StrongGeodesicConvexOn univ 0
      (interactionEnergy W o) := by
  intro b μ _ ν _ t ht ht1
  have hproj : projIcc 0 1 zero_le_one t = ⟨t, ht, ht1⟩ := projIcc_of_mem zero_le_one ⟨ht, ht1⟩
  change interactionEnergy W o (WassersteinTwoProbability.anchoredInterpolation b μ ν
      (projIcc 0 1 zero_le_one t)) ≤
    (1 - t) * interactionEnergy W o μ + t * interactionEnergy W o ν -
      0 / 2 * t * (1 - t) * (wassersteinTwoAnchoredGeodesicSpace o).dsq μ ν
  rw [hproj]
  simp only [zero_div, zero_mul, sub_zero]
  let t0 : unitInterval := ⟨t, ht, ht1⟩
  let π := (WassersteinTwoProbability.anchoredPlan b μ ν : Measure (H × H))
  have hπ := WassersteinTwoProbability.isCoupling_anchoredPlan b μ ν
  let γ := WassersteinTwoProbability.anchoredInterpolation b μ ν t0
  have hm : Measurable (fun p : H × H ↦ AffineMap.lineMap p.1 p.2 t) := measurable_lineMap_pair t
  have hprod_line : ((γ.toProbabilityMeasure : Measure H).prod
      (γ.toProbabilityMeasure : Measure H)) =
      (π.prod π).map (Prod.map (fun p ↦ AffineMap.lineMap p.1 p.2 t)
        (fun p ↦ AffineMap.lineMap p.1 p.2 t)) := by
    rw [← Measure.map_prod_map π π hm hm]
    rfl
  have hprod_fst : ((μ.toProbabilityMeasure : Measure H).prod
      (μ.toProbabilityMeasure : Measure H)) =
      (π.prod π).map (Prod.map Prod.fst Prod.fst) := by
    rw [← Measure.map_prod_map π π measurable_fst measurable_fst, hπ.map_fst]
  have hprod_snd : ((ν.toProbabilityMeasure : Measure H).prod
      (ν.toProbabilityMeasure : Measure H)) =
      (π.prod π).map (Prod.map Prod.snd Prod.snd) := by
    rw [← Measure.map_prod_map π π measurable_snd measurable_snd, hπ.map_snd]
  have hi_γ := integrable_interactionEnergy hW hnonneg C hbound γ
  have hi_μ := integrable_interactionEnergy hW hnonneg C hbound μ
  have hi_ν := integrable_interactionEnergy hW hnonneg C hbound ν
  have hi_L : Integrable (fun q : (H × H) × (H × H) ↦
      W (AffineMap.lineMap q.1.1 q.1.2 t - AffineMap.lineMap q.2.1 q.2.2 t)) (π.prod π) := by
    have hmap : Integrable (fun p : H × H ↦ W (p.1 - p.2))
        ((π.prod π).map (Prod.map (fun p ↦ AffineMap.lineMap p.1 p.2 t)
          (fun p ↦ AffineMap.lineMap p.1 p.2 t))) := hprod_line ▸ hi_γ
    exact (integrable_map_measure hmap.aestronglyMeasurable
      (hm.prodMap hm).aemeasurable).mp hmap
  have hi_F : Integrable (fun q : (H × H) × (H × H) ↦ W (q.1.1 - q.2.1)) (π.prod π) := by
    have hmap : Integrable (fun p : H × H ↦ W (p.1 - p.2))
        ((π.prod π).map (Prod.map Prod.fst Prod.fst)) := hprod_fst ▸ hi_μ
    exact (integrable_map_measure hmap.aestronglyMeasurable
      (measurable_fst.prodMap measurable_fst).aemeasurable).mp hmap
  have hi_S : Integrable (fun q : (H × H) × (H × H) ↦ W (q.1.2 - q.2.2)) (π.prod π) := by
    have hmap : Integrable (fun p : H × H ↦ W (p.1 - p.2))
        ((π.prod π).map (Prod.map Prod.snd Prod.snd)) := hprod_snd ▸ hi_ν
    exact (integrable_map_measure hmap.aestronglyMeasurable
      (measurable_snd.prodMap measurable_snd).aemeasurable).mp hmap
  have hpt : ∀ q : (H × H) × (H × H),
      W (AffineMap.lineMap q.1.1 q.1.2 t - AffineMap.lineMap q.2.1 q.2.2 t) ≤
        (1 - t) * W (q.1.1 - q.2.1) + t * W (q.1.2 - q.2.2) := fun q ↦ by
    have hlin : AffineMap.lineMap q.1.1 q.1.2 t - AffineMap.lineMap q.2.1 q.2.2 t =
        (1 - t) • (q.1.1 - q.2.1) + t • (q.1.2 - q.2.2) := by
      simp only [AffineMap.lineMap_apply_module]
      module
    rw [hlin]
    exact hconv.2 (mem_univ _) (mem_univ _) (sub_nonneg.mpr ht1) ht (by ring)
  have hint := integral_mono hi_L ((hi_F.const_mul (1 - t)).add (hi_S.const_mul t)) hpt
  dsimp only [Pi.add_apply] at hint
  rw [integral_add (hi_F.const_mul (1 - t)) (hi_S.const_mul t),
    integral_const_mul, integral_const_mul] at hint
  have hL : (∫ q, W (AffineMap.lineMap q.1.1 q.1.2 t - AffineMap.lineMap q.2.1 q.2.2 t)
      ∂(π.prod π)) = ∫ p : H × H, W (p.1 - p.2) ∂((γ.toProbabilityMeasure : Measure H).prod
        (γ.toProbabilityMeasure : Measure H)) := by
    rw [hprod_line]
    exact (integral_map (hm.prodMap hm).aemeasurable
      (hW.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (f := fun p : H × H ↦ W (p.1 - p.2))).symm
  have h1 : (∫ q, W (q.1.1 - q.2.1) ∂(π.prod π)) =
      ∫ p : H × H, W (p.1 - p.2) ∂((μ.toProbabilityMeasure : Measure H).prod
        (μ.toProbabilityMeasure : Measure H)) := by
    rw [hprod_fst]
    exact (integral_map (measurable_fst.prodMap measurable_fst).aemeasurable
      (hW.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (f := fun p : H × H ↦ W (p.1 - p.2))).symm
  have h2 : (∫ q, W (q.1.2 - q.2.2) ∂(π.prod π)) =
      ∫ p : H × H, W (p.1 - p.2) ∂((ν.toProbabilityMeasure : Measure H).prod
        (ν.toProbabilityMeasure : Measure H)) := by
    rw [hprod_snd]
    exact (integral_map (measurable_snd.prodMap measurable_snd).aemeasurable
      (hW.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (f := fun p : H × H ↦ W (p.1 - p.2))).symm
  dsimp [interactionEnergy]
  nlinarith [hint, hL, h1, h2]

private lemma interaction_initial_slope_le (o : H) {W : H → ℝ} (hW : Continuous W)
    (hnonneg : ∀ u, 0 ≤ W u) (C : ℝ) (hbound : ∀ u, W u ≤ C * (1 + ‖u‖ ^ 2))
    {gW : H → H} (hg_sub : ∀ u v, W u - W v ≤ inner ℝ (gW u) (u - v))
    {μ₀ : WassersteinTwoProbability o} (hg_m : StronglyMeasurable gW)
    (hg_lp2 : MemLp (fun p : H × H ↦ gW (p.1 - p.2)) 2
      ((μ₀.toProbabilityMeasure : Measure H).prod (μ₀.toProbabilityMeasure : Measure H)))
    (z : WassersteinTwoProbability o) :
    interactionEnergy W o μ₀ - interactionEnergy W o z ≤
      √(∫ p : H × H, ‖gW (p.1 - p.2)‖ ^ 2
        ∂((μ₀.toProbabilityMeasure : Measure H).prod (μ₀.toProbabilityMeasure : Measure H))) *
        dist μ₀ z := by
  let π := (WassersteinTwoProbability.optimalPlan μ₀ z : Measure (H × H))
  have hπ := WassersteinTwoProbability.isCoupling_optimalPlan μ₀ z
  have hprod_fst : ((μ₀.toProbabilityMeasure : Measure H).prod
      (μ₀.toProbabilityMeasure : Measure H)) =
      (π.prod π).map (Prod.map Prod.fst Prod.fst) := by
    rw [← Measure.map_prod_map π π measurable_fst measurable_fst, hπ.map_fst]
  have hprod_snd : ((z.toProbabilityMeasure : Measure H).prod
      (z.toProbabilityMeasure : Measure H)) =
      (π.prod π).map (Prod.map Prod.snd Prod.snd) := by
    rw [← Measure.map_prod_map π π measurable_snd measurable_snd, hπ.map_snd]
  have hi_0 := integrable_interactionEnergy hW hnonneg C hbound μ₀
  have hi_z := integrable_interactionEnergy hW hnonneg C hbound z
  have hi_F : Integrable (fun q : (H × H) × (H × H) ↦ W (q.1.1 - q.2.1)) (π.prod π) := by
    have hmap : Integrable (fun p : H × H ↦ W (p.1 - p.2))
        ((π.prod π).map (Prod.map Prod.fst Prod.fst)) := hprod_fst ▸ hi_0
    exact (integrable_map_measure hmap.aestronglyMeasurable
      (measurable_fst.prodMap measurable_fst).aemeasurable).mp hmap
  have hi_S : Integrable (fun q : (H × H) × (H × H) ↦ W (q.1.2 - q.2.2)) (π.prod π) := by
    have hmap : Integrable (fun p : H × H ↦ W (p.1 - p.2))
        ((π.prod π).map (Prod.map Prod.snd Prod.snd)) := hprod_snd ▸ hi_z
    exact (integrable_map_measure hmap.aestronglyMeasurable
      (measurable_snd.prodMap measurable_snd).aemeasurable).mp hmap
  have hg2_prod : Integrable (fun p : H × H ↦ ‖gW (p.1 - p.2)‖ ^ 2)
      ((μ₀.toProbabilityMeasure : Measure H).prod (μ₀.toProbabilityMeasure : Measure H)) :=
    hg_lp2.norm.integrable_sq
  have hi_g2 : Integrable (fun q : (H × H) × (H × H) ↦ ‖gW (q.1.1 - q.2.1)‖ ^ 2) (π.prod π) := by
    have hmap : Integrable (fun p : H × H ↦ ‖gW (p.1 - p.2)‖ ^ 2)
        ((π.prod π).map (Prod.map Prod.fst Prod.fst)) := hprod_fst ▸ hg2_prod
    exact (integrable_map_measure hmap.aestronglyMeasurable
      (measurable_fst.prodMap measurable_fst).aemeasurable).mp hmap
  obtain ⟨hi_d, hd_eq⟩ := integrable_dist_sq_optimalPlan μ₀ z
  have hi_d1 : Integrable (fun q : (H × H) × (H × H) ↦ dist q.1.1 q.1.2 ^ 2) (π.prod π) := by
    have hmap : Integrable (fun p : H × H ↦ dist p.1 p.2 ^ 2)
        (Measure.map Prod.fst (π.prod π)) := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
      exact hi_d
    exact (integrable_map_measure hmap.aestronglyMeasurable measurable_fst.aemeasurable).mp hmap
  have hi_d2 : Integrable (fun q : (H × H) × (H × H) ↦ dist q.2.1 q.2.2 ^ 2) (π.prod π) := by
    have hmap : Integrable (fun p : H × H ↦ dist p.1 p.2 ^ 2)
        (Measure.map Prod.snd (π.prod π)) := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
      exact hi_d
    exact (integrable_map_measure hmap.aestronglyMeasurable measurable_snd.aemeasurable).mp hmap
  have hm_g : StronglyMeasurable (fun q : (H × H) × (H × H) ↦ ‖gW (q.1.1 - q.2.1)‖) :=
    (hg_m.comp_measurable
      (by fun_prop : Measurable (fun q : (H × H) × (H × H) ↦ q.1.1 - q.2.1))).norm
  obtain ⟨hi_cs1, hcs1⟩ := cauchy_schwarz_integral_le (π.prod π)
    (a := fun q ↦ ‖gW (q.1.1 - q.2.1)‖) (b := fun q ↦ dist q.1.1 q.1.2)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ dist_nonneg) hm_g (by fun_prop) hi_g2 hi_d1
  obtain ⟨hi_cs2, hcs2⟩ := cauchy_schwarz_integral_le (π.prod π)
    (a := fun q ↦ ‖gW (q.1.1 - q.2.1)‖) (b := fun q ↦ dist q.2.1 q.2.2)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ dist_nonneg) hm_g (by fun_prop) hi_g2 hi_d2
  have hpt : ∀ q : (H × H) × (H × H), W (q.1.1 - q.2.1) - W (q.1.2 - q.2.2) ≤
      ‖gW (q.1.1 - q.2.1)‖ * dist q.1.1 q.1.2 +
        ‖gW (q.1.1 - q.2.1)‖ * dist q.2.1 q.2.2 := fun q ↦ by
    have hsub : (q.1.1 - q.2.1) - (q.1.2 - q.2.2) = (q.1.1 - q.1.2) - (q.2.1 - q.2.2) := by abel
    have h1 := hg_sub (q.1.1 - q.2.1) (q.1.2 - q.2.2)
    rw [hsub] at h1
    have h2 : inner ℝ (gW (q.1.1 - q.2.1)) ((q.1.1 - q.1.2) - (q.2.1 - q.2.2)) ≤
        ‖gW (q.1.1 - q.2.1)‖ * (dist q.1.1 q.1.2 + dist q.2.1 q.2.2) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm] using norm_sub_le (q.1.1 - q.1.2) (q.2.1 - q.2.2))
        (norm_nonneg _))
    linarith [h1, h2]
  have hint := integral_mono (hi_F.sub hi_S) (hi_cs1.add hi_cs2) hpt
  dsimp only [Pi.sub_apply, Pi.add_apply] at hint
  rw [integral_sub hi_F hi_S, integral_add hi_cs1 hi_cs2] at hint
  have h1 : (∫ q, W (q.1.1 - q.2.1) ∂(π.prod π)) =
      ∫ p : H × H, W (p.1 - p.2) ∂((μ₀.toProbabilityMeasure : Measure H).prod
        (μ₀.toProbabilityMeasure : Measure H)) := by
    rw [hprod_fst]
    exact (integral_map (measurable_fst.prodMap measurable_fst).aemeasurable
      (hW.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (f := fun p : H × H ↦ W (p.1 - p.2))).symm
  have h2 : (∫ q, W (q.1.2 - q.2.2) ∂(π.prod π)) =
      ∫ p : H × H, W (p.1 - p.2) ∂((z.toProbabilityMeasure : Measure H).prod
        (z.toProbabilityMeasure : Measure H)) := by
    rw [hprod_snd]
    exact (integral_map (measurable_snd.prodMap measurable_snd).aemeasurable
      (hW.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (f := fun p : H × H ↦ W (p.1 - p.2))).symm
  have hg_eq : (∫ q, ‖gW (q.1.1 - q.2.1)‖ ^ 2 ∂(π.prod π)) =
      ∫ p : H × H, ‖gW (p.1 - p.2)‖ ^ 2 ∂((μ₀.toProbabilityMeasure : Measure H).prod
        (μ₀.toProbabilityMeasure : Measure H)) := by
    have hm2 : AEStronglyMeasurable (fun p : H × H ↦ ‖gW (p.1 - p.2)‖ ^ 2)
        ((μ₀.toProbabilityMeasure : Measure H).prod (μ₀.toProbabilityMeasure : Measure H)) :=
      ((continuous_pow 2).comp_stronglyMeasurable
        (hg_m.comp_measurable
          (by fun_prop : Measurable (fun p : H × H ↦ p.1 - p.2))).norm).aestronglyMeasurable
    rw [hprod_fst]
    exact (integral_map (measurable_fst.prodMap measurable_fst).aemeasurable (hprod_fst ▸ hm2)
      (f := fun p : H × H ↦ ‖gW (p.1 - p.2)‖ ^ 2)).symm
  have hd1_eq' : (∫ q : (H × H) × (H × H), dist q.1.1 q.1.2 ^ 2 ∂(π.prod π)) = dist μ₀ z ^ 2 := by
    rw [← integral_map measurable_fst.aemeasurable
      (by fun_prop : Measurable (fun p : H × H ↦ dist p.1 p.2 ^ 2)).aestronglyMeasurable
      (f := fun p : H × H ↦ dist p.1 p.2 ^ 2),
      Measure.map_fst_prod, measure_univ, one_smul, hd_eq]
  have hd2_eq' : (∫ q : (H × H) × (H × H), dist q.2.1 q.2.2 ^ 2 ∂(π.prod π)) = dist μ₀ z ^ 2 := by
    rw [← integral_map measurable_snd.aemeasurable
      (by fun_prop : Measurable (fun p : H × H ↦ dist p.1 p.2 ^ 2)).aestronglyMeasurable
      (f := fun p : H × H ↦ dist p.1 p.2 ^ 2),
      Measure.map_snd_prod, measure_univ, one_smul, hd_eq]
  rw [hg_eq, hd1_eq', Real.sqrt_sq dist_nonneg] at hcs1
  rw [hg_eq, hd2_eq', Real.sqrt_sq dist_nonneg] at hcs2
  dsimp [interactionEnergy]
  linarith [hint, h1, h2, hcs1, hcs2]

/-- **Discharged JKO continuum limit & `EVI_κ` flow for potential + interaction (`23.14`–`23.15`).**
In an arbitrary complete separable real inner-product space `H`, for any free energy
`φ(μ) = ∫ V dμ + (1/2) ∬ W(x - y) dμ(x) dμ(y)` where `V` is continuous, nonnegative, quadratically
bounded, and `κ`-strongly convex (`0 ≤ κ`), `W` is continuous, nonnegative, quadratically bounded,
and convex, and `μ₀ ∈ P₂(H)` admits `L²` subgradients `gV` (`L²(μ₀)`) and `gW` (`L²(μ₀ × μ₀)`), all
`Limit.lean` hypotheses are discharged automatically to yield a continuum `IsMetricEVI φ univ κ U`
gradient flow starting at `U 0 = μ₀`. This differs from `[ambrosio2008]` by specializing the
ambient metric space to `WassersteinTwoProbability o` and discharging slope via Bochner `L²`. -/
@[main_result, cite ambrosio2008 "Wasserstein gradient flow for potential and interaction energy"
  (relation := adapted)]
theorem exists_wasserstein_interaction_gradient_flow (o : H)
    {V W : H → ℝ} (hV : Continuous V) (hV_nn : ∀ x, 0 ≤ V x)
    (CV : ℝ) (hV_bd : ∀ x, V x ≤ CV * (1 + dist x o ^ 2))
    {κ : ℝ} (hκ : 0 ≤ κ) (hV_cvx : ConvexOn ℝ univ (fun x ↦ V x - κ / 2 * dist x o ^ 2))
    (hW : Continuous W) (hW_nn : ∀ u, 0 ≤ W u)
    (CW : ℝ) (hW_bd : ∀ u, W u ≤ CW * (1 + ‖u‖ ^ 2)) (hW_cvx : ConvexOn ℝ univ W)
    {gV gW : H → H} (hgV_sub : ∀ x y, V x - V y ≤ inner ℝ (gV x) (x - y))
    (hgW_sub : ∀ u v, W u - W v ≤ inner ℝ (gW u) (u - v))
    (μ₀ : WassersteinTwoProbability o)
    (hgV_m : StronglyMeasurable gV) (hgV_lp2 : MemLp gV 2 (μ₀.toProbabilityMeasure : Measure H))
    (hgW_m : StronglyMeasurable gW)
    (hgW_lp2 : MemLp (fun p : H × H ↦ gW (p.1 - p.2)) 2
      ((μ₀.toProbabilityMeasure : Measure H).prod (μ₀.toProbabilityMeasure : Measure H))) :
    let φ : WassersteinTwoProbability o → ℝ := fun μ ↦
      (∫ x, V x ∂(μ.toProbabilityMeasure : Measure H)) + interactionEnergy W o μ
    ∃ U : ℝ → WassersteinTwoProbability o, U 0 = μ₀ ∧ IsMetricEVI φ univ κ U ∧
      (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → φ (U b) ≤ φ (U a)) := by
  intro φ
  have hS : (wassersteinTwoAnchoredGeodesicSpace o).InterpClosed (univ : Set _) :=
    fun _ _ _ _ _ _ _ _ ↦ mem_univ _
  have hφV := potential_strong_geodesic_convex_of_lambda_convex o hV hV_nn CV hV_bd hκ hV_cvx
  have hφW := interaction_strong_geodesic_convex o hW hW_nn CW hW_bd hW_cvx
  have hφ : (wassersteinTwoAnchoredGeodesicSpace o).StrongGeodesicConvexOn univ κ φ := by
    intro b y hy z hz r hr hr'
    have h1 := hφV b hy hz r hr hr'
    have h2 := hφW b hy hz r hr hr'
    simp only [zero_div, zero_mul, sub_zero] at h2
    dsimp [φ]
    linarith [h1, h2]
  have hLSC : LowerSemicontinuous φ :=
    (lowerSemicontinuous_potential_w2 o hV hV_nn CV hV_bd).add
      (lowerSemicontinuous_interactionEnergy o hW hW_nn CW hW_bd)
  have hepi : IsClosed {p : WassersteinTwoProbability o × ℝ | p.1 ∈ univ ∧ φ p.1 ≤ p.2} :=
    isClosed_epigraph_of_lsc hLSC
  have hlower : BddBelow (φ '' univ) := ⟨0, by
    rintro _ ⟨μ, _, rfl⟩
    exact add_nonneg (integral_nonneg hV_nn)
      (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ hW_nn _))⟩
  let MV := √(∫ x, ‖gV x‖ ^ 2 ∂(μ₀.toProbabilityMeasure : Measure H))
  let MW := √(∫ p : H × H, ‖gW (p.1 - p.2)‖ ^ 2
    ∂((μ₀.toProbabilityMeasure : Measure H).prod (μ₀.toProbabilityMeasure : Measure H)))
  have hs : ∀ z ∈ (univ : Set (WassersteinTwoProbability o)),
      φ μ₀ - φ z ≤ (MV + MW) * dist μ₀ z := fun z _ ↦ by
    have h1 := potential_initial_slope_le o hV hV_nn CV hV_bd hgV_sub hgV_m hgV_lp2 z
    have h2 := interaction_initial_slope_le o hW hW_nn CW hW_bd hgW_sub hgW_m hgW_lp2 z
    dsimp [φ, MV, MW]
    linarith [h1, h2]
  obtain ⟨U, hU0, hEVI⟩ := exists_isMetricEVI_of_minimizingMovement
    (wassersteinTwoAnchoredGeodesicSpace_dsq o) hS isClosed_univ hepi hlower hκ hφ
    (mem_univ μ₀) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hs
  exact ⟨U, hU0, hEVI, fun ha hab ↦ hEVI.energy_antitone hκ ha hab⟩

/-- **General-curvature `W₂` EVI contraction, uniqueness, and equilibrium rate (`23.15`, `23.16`).**
In an arbitrary complete separable Hilbert space `H`, for any curvature `κ : ℝ`:
1. Any two `IsMetricEVI φ S κ` trajectories in `WassersteinTwoProbability o` contract as
   `dist (U b) (V b)² ≤ exp(-2κ(b - a)) dist (U a) (V a)²` and agree whenever `U 0 = V 0`.
2. If `φ` is `κ`-strongly geodesically convex along `wassersteinTwoAnchoredGeodesicSpace o` on `S`
   and `μStar ∈ S` minimizes `φ` on `S`, every `IsMetricEVI φ S κ` flow converges exponentially:
   `dist (U t) μStar² ≤ exp(-2κ t) dist (U 0) μStar²`. This differs from `[ambrosio2008]` by
   packaging contraction, uniqueness, and minimizer stability on `WassersteinTwoProbability o`. -/
@[main_result, cite ambrosio2008 "Wasserstein EVI contraction and exponential convergence to target"
  (relation := adapted)]
theorem wasserstein_lambda_convex_evi_contraction_and_equilibrium (o : H)
    {φ : WassersteinTwoProbability o → ℝ} {S : Set (WassersteinTwoProbability o)}
    {κ : ℝ} {U V : ℝ → WassersteinTwoProbability o}
    (hU : IsMetricEVI φ S κ U) (hV : IsMetricEVI φ S κ V) :
    (∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      dist (U b) (V b) ^ 2 ≤ Real.exp (-2 * κ * (b - a)) * dist (U a) (V a) ^ 2) ∧
    (U 0 = V 0 → ∀ t ≥ 0, U t = V t) ∧
    ((wassersteinTwoAnchoredGeodesicSpace o).InterpClosed S →
      (wassersteinTwoAnchoredGeodesicSpace o).StrongGeodesicConvexOn S κ φ →
      ∀ {μStar : WassersteinTwoProbability o}, μStar ∈ S → (∀ z ∈ S, φ μStar ≤ φ z) →
      ∀ t ≥ 0, dist (U t) μStar ^ 2 ≤ Real.exp (-2 * κ * t) * dist (U 0) μStar ^ 2) := by
  refine ⟨fun ha hab ↦ hU.exponential_contraction hV ha hab, fun h0 t ht ↦ ?_,
    fun hS hφ μStar hμS hmin t ht ↦ ?_⟩
  · have hle := hU.exponential_contraction hV le_rfl ht
    rw [h0, dist_self, zero_pow two_ne_zero, mul_zero] at hle
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  · have hconst := isMetricEVI_const_of_isMinOn (wassersteinTwoAnchoredGeodesicSpace_dsq o)
      hS hφ hμS hmin
    simpa only [sub_zero] using hU.exponential_contraction hconst le_rfl ht

end InteractionEnergy

end HilbertWassersteinFlow

end OptimizationDynamics

