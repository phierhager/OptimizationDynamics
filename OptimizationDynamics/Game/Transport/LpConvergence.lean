/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.LpMetric
import OptimizationDynamics.Game.Transport.PolishKantorovich
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OptimizationDynamics.Meta.Provenance

/-!
# General Wasserstein-`p` Convergence Characterization (`23.01`)

This module completes Section `23.01` at full generality by proving the equivalence between
`WassersteinPProbability p o` convergence (`1 ≤ p < ∞`) and simultaneous weak convergence plus
convergence of the `p`-th moments about `o` (`[villani2009]`, Theorem 6.9):

* `tendsto_integral_uniform_bounded_oneLipschitz_of_tendsto_weak`: weak convergence on any
  second-countable Borel metric space implies uniform convergence of integrals over all
  `1`-Lipschitz functions bounded in `[-1, 1]` (via a finite open-ball cutoff and a finite net on
  the finite-dimensional cube `[-1, 1]^N`).
* `tendsto_boundedMin_cost_of_tendsto_weak`: consequently, the bounded-metric `W_{1, min d 1}`
  transport cost converges to `0`.
* `tendsto_wassersteinP_of_tendsto_weak_and_moment` and
  `wassersteinP_tendsto_iff_weak_and_moment`: full equivalence
  `Tendsto μs l (𝓝 μ) ↔ Tendsto weak ∧ Tendsto (∫ dist x o ^ p ∂μ_i)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset OptimizationDynamics
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ProbabilityTheory

section UniformWeakBoundedLipschitz

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem lipschitzWith_boundedMin_cost (x x' y y' : X) :
    |min (dist x y) 1 - min (dist x' y') 1| ≤ (1 : ℝ≥0) * (dist x x' + dist y y') := by
  rw [NNReal.coe_one, one_mul, abs_sub_le_iff]
  have h1 (a a' b b' : X) : min (dist a b) 1 - min (dist a' b') 1 ≤ dist a a' + dist b b' := by
    rcases le_total (dist a' b') 1 with h | h
    · rw [min_eq_left h]
      have htri : dist a b ≤ dist a a' + dist a' b' + dist b' b := by
        linarith [dist_triangle a a' b, dist_triangle a' b' b]
      linarith [min_le_left (dist a b) 1, dist_comm b b']
    · rw [min_eq_right h]
      linarith [min_le_right (dist a b) 1, dist_nonneg (x := a) (y := a'),
        dist_nonneg (x := b) (y := b')]
  exact ⟨h1 x x' y y', by simpa [dist_comm x' x, dist_comm y' y] using h1 x' x y' y⟩

omit [MeasurableSpace X] [BorelSpace X] in
private theorem min_dist_one_triangle (x y z : X) :
    min (dist x z) 1 ≤ min (dist x y) 1 + min (dist y z) 1 := by
  by_cases h : dist x y ≤ 1 ∧ dist y z ≤ 1
  · rw [min_eq_left h.1, min_eq_left h.2]
    exact (min_le_left _ _).trans (dist_triangle x y z)
  · rcases not_and_or.mp h with h1 | h2
    · have hx : 1 ≤ dist x y := le_of_not_ge h1
      linarith [min_le_right (dist x z) 1, le_min hx le_rfl,
        le_min (dist_nonneg (x := y) (y := z)) zero_le_one]
    · have hy : 1 ≤ dist y z := le_of_not_ge h2
      linarith [min_le_right (dist x z) 1, le_min hy le_rfl,
        le_min (dist_nonneg (x := x) (y := y)) zero_le_one]

private theorem exists_finite_net_cube (N : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ V : Finset (Fin N → ℝ),
      ∀ w : Fin N → ℝ, (∀ j, |w j| ≤ 1) → ∃ v ∈ V, ∀ j, |w j - v j| < r := by
  let K : Set (Fin N → ℝ) := Set.univ.pi (fun _ ↦ Set.Icc (-1 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨t, ht_fin, ht_sub⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded r hr
  refine ⟨ht_fin.toFinset, fun w hw ↦ ?_⟩
  have hw_mem : w ∈ K := fun j _ ↦ abs_le.mp (hw j)
  have hmem := ht_sub hw_mem
  simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hmem
  obtain ⟨v, hv_mem, hv_dist⟩ := hmem
  refine ⟨v, ht_fin.mem_toFinset.mpr hv_mem, fun j ↦ ?_⟩
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist w v j).trans_lt hv_dist

/-- On any second-countable Borel metric space, weak convergence `μ_i → μ` implies uniform
convergence `∫ φ dμ_i → ∫ φ dμ` over the family `{φ | LipschitzWith 1 φ ∧ ∀ x, |φ x| ≤ 1}`. -/
theorem tendsto_integral_uniform_bounded_oneLipschitz_of_tendsto_weak
    [SecondCountableTopology X] {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hweak : Tendsto μs l (𝓝 μ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ φ : X → ℝ, LipschitzWith 1 φ → (∀ x, |φ x| ≤ 1) →
      |∫ x, φ x ∂(μs i : Measure X) - ∫ x, φ x ∂(μ : Measure X)| < ε := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq X
  let r : ℝ := ε / 20
  have hr : 0 < r := by positivity
  let U (N : ℕ) : Set X := ⋃ j : Fin N, Metric.ball (s j) (r / 2)
  have hU_open (N : ℕ) : IsOpen (U N) := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hU_mono : Monotone U := fun m n hmn x hx ↦ by
    simp only [U, Set.mem_iUnion, Metric.mem_ball] at hx ⊢
    obtain ⟨j, hj⟩ := hx
    exact ⟨⟨j.1, lt_of_lt_of_le j.2 hmn⟩, hj⟩
  have hU_univ : (⋃ N : ℕ, U N) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, U, Metric.mem_ball, Set.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hs x (r / 2) (by positivity)
    exact ⟨k + 1, ⟨k, Nat.lt_succ_self k⟩, hk⟩
  have hU_lim : Tendsto (fun N : ℕ ↦ (μ : Measure X) (U N)) atTop (𝓝 ((μ : Measure X) Set.univ)) :=
    hU_univ ▸ tendsto_measure_iUnion_atTop hU_mono
  rw [measure_univ] at hU_lim
  have hμ_ev : ∀ᶠ N in atTop, ENNReal.ofReal (1 - r) < (μ : Measure X) (U N) :=
    hU_lim.eventually (eventually_gt_nhds (by
      have h1 : 1 - r < 1 := by linarith
      simpa using (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr h1))
  obtain ⟨N, hN_raw⟩ := hμ_ev.exists
  let N' : ℕ := max N 1
  have hN'_pos : 0 < N' := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  have hN : ENNReal.ofReal (1 - r) < (μ : Measure X) (U N') :=
    lt_of_lt_of_le hN_raw (measure_mono (hU_mono (le_max_left N 1)))
  let G : Set X := ⋃ j : Fin N', Metric.ball (s j) r
  have hG_open : IsOpen G := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hG_meas : MeasurableSet G := hG_open.measurableSet
  let dFun : X → ℝ := fun x ↦ Finset.univ.inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN'_pos⟩⟩) (fun j : Fin N' ↦ dist x (s j))
  have hdFun_lip : LipschitzWith 1 dFun := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
    have h1 (a b : X) : dFun a - dFun b ≤ dist a b := by
      obtain ⟨j, hj, hmin⟩ := Finset.univ.exists_mem_eq_inf'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN'_pos⟩⟩) (fun j : Fin N' ↦ dist b (s j))
      have hle := Finset.univ.inf'_le (fun k : Fin N' ↦ dist a (s k)) hj
      change Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN'_pos⟩⟩)
          (fun k : Fin N' ↦ dist a (s k)) -
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN'_pos⟩⟩)
          (fun j : Fin N' ↦ dist b (s j)) ≤ dist a b
      linarith [dist_triangle a b (s j), hmin]
    exact ⟨h1 x y, by simpa [dist_comm y x] using h1 y x⟩
  let χ0 : X → ℝ := fun x ↦ max 0 (min 1 (2 - 2 / r * dFun x))
  have hχ0_cont : Continuous χ0 :=
    continuous_const.max (continuous_const.min (continuous_const.sub
      (continuous_const.mul hdFun_lip.continuous)))
  have hχ0_range (x : X) : 0 ≤ χ0 x ∧ χ0 x ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let χ : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨χ0, hχ0_cont⟩ 1 fun x y ↦ by
    change |χ0 x - χ0 y| ≤ 1
    rw [abs_sub_le_iff]
    constructor <;> linarith [hχ0_range x, hχ0_range y]
  have hχ_one_on_U (x : X) (hx : x ∈ U N') : χ x = 1 := by
    simp only [U, Set.mem_iUnion, Metric.mem_ball] at hx
    obtain ⟨j, hj⟩ := hx
    have hd : dFun x < r / 2 :=
      (Finset.univ.inf'_le (fun k : Fin N' ↦ dist x (s k)) (Finset.mem_univ j)).trans_lt hj
    have h2 : 1 ≤ 2 - 2 / r * dFun x := by
      have hmul : 2 / r * dFun x < 2 / r * (r / 2) := mul_lt_mul_of_pos_left hd (by positivity)
      have hr2 : 2 / r * (r / 2) = 1 := by field_simp [hr.ne']
      linarith
    change max 0 (min 1 (2 - 2 / r * dFun x)) = 1
    rw [min_eq_left h2, max_eq_right zero_le_one]
  have hχ_zero_outside_G (x : X) (hx : x ∉ G) : χ x = 0 := by
    simp only [G, Set.mem_iUnion, Metric.mem_ball, not_exists, not_lt] at hx
    have hd : r ≤ dFun x := Finset.le_inf' _ _ fun j _ ↦ hx j
    have h2 : 2 - 2 / r * dFun x ≤ 0 := by
      have hmul : 2 / r * r ≤ 2 / r * dFun x := mul_le_mul_of_nonneg_left hd (by positivity)
      have hr2 : 2 / r * r = 2 := by field_simp [hr.ne']
      linarith
    change max 0 (min 1 (2 - 2 / r * dFun x)) = 0
    rw [min_eq_right (h2.trans zero_le_one), max_eq_left h2]
  have hχ_le_indG (x : X) : χ x ≤ Set.indicator G 1 x := by
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx]; exact (hχ0_range x).2
    · rw [Set.indicator_of_notMem hx, hχ_zero_outside_G x hx]
  have hμ_χ_gt : 1 - r < ∫ x, χ x ∂(μ : Measure X) := by
    have hμ_real : 1 - r < (μ : Measure X).real (U N') := by
      by_cases h1r : 1 - r ≤ 0
      · have hpos : (0 : ℝ) < (μ : Measure X).real (U N') := by
          have : 0 < (μ : Measure X) (U N') := (zero_le.trans_lt hN)
          exact ENNReal.toReal_pos this.ne' (measure_ne_top _ _)
        linarith
      · have h1r' : 0 < 1 - r := lt_of_not_ge h1r
        have := ENNReal.toReal_strict_mono (measure_ne_top (μ : Measure X) (U N')) hN
        simpa [Measure.real_def, ENNReal.toReal_ofReal h1r'.le] using this
    have hle : (μ : Measure X).real (U N') ≤ ∫ x, χ x ∂(μ : Measure X) := by
      have hind_le : ∀ x, Set.indicator (U N') 1 x ≤ χ x := fun x ↦ by
        by_cases hx : x ∈ U N'
        · rw [Set.indicator_of_mem hx, hχ_one_on_U x hx]; rfl
        · rw [Set.indicator_of_notMem hx]; exact (hχ0_range x).1
      have hind_int : Integrable (Set.indicator (U N') (1 : X → ℝ)) (μ : Measure X) :=
        (integrable_const (1 : ℝ)).indicator (hU_open N').measurableSet
      have hm := integral_mono hind_int (χ.integrable _) hind_le
      simpa [integral_indicator_one (hU_open N').measurableSet] using hm
    exact hμ_real.trans_le hle
  have hμ_Gc : (μ : Measure X).real Gᶜ < r := by
    have hind_int : Integrable (Set.indicator G (1 : X → ℝ)) (μ : Measure X) :=
      (integrable_const (1 : ℝ)).indicator hG_meas
    have hle := integral_mono (χ.integrable _) hind_int hχ_le_indG
    rw [integral_indicator_one hG_meas] at hle
    have hcomp : (μ : Measure X).real G + (μ : Measure X).real Gᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hG_meas.compl, Set.union_compl_self]
      simp [Measure.real_def]
    linarith
  have hχ_tend : Tendsto (fun i ↦ ∫ x, χ x ∂(μs i : Measure X)) l
      (𝓝 (∫ x, χ x ∂(μ : Measure X))) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction χ).continuousAt.tendsto.comp
      hweak
  have hμs_Gc_ev : ∀ᶠ i in l, (μs i : Measure X).real Gᶜ < r := by
    refine (hχ_tend.eventually (eventually_gt_nhds hμ_χ_gt)).mono fun i hi ↦ ?_
    have hind_int : Integrable (Set.indicator G (1 : X → ℝ)) (μs i : Measure X) :=
      (integrable_const (1 : ℝ)).indicator hG_meas
    have hle := integral_mono (χ.integrable _) hind_int hχ_le_indG
    rw [integral_indicator_one hG_meas] at hle
    have hcomp : (μs i : Measure X).real G + (μs i : Measure X).real Gᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hG_meas.compl, Set.union_compl_self]
      simp [Measure.real_def]
    linarith
  obtain ⟨V, hV⟩ := exists_finite_net_cube N' hr
  let gFun (v : Fin N' → ℝ) (x : X) : ℝ :=
    max (-1) (min 1 (Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN'_pos⟩⟩) (fun j : Fin N' ↦ v j + dist x (s j))))
  have hg_cont (v : Fin N' → ℝ) : Continuous (gFun v) := by
    have hinf_lip : LipschitzWith 1 (fun x : X ↦ Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN'_pos⟩⟩) (fun j : Fin N' ↦ v j + dist x (s j))) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
      have h1 (a b : X) :
          Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN'_pos⟩⟩)
              (fun j : Fin N' ↦ v j + dist a (s j)) -
            Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN'_pos⟩⟩)
              (fun j : Fin N' ↦ v j + dist b (s j)) ≤ dist a b := by
        obtain ⟨j, hj, hmin⟩ := Finset.univ.exists_mem_eq_inf'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN'_pos⟩⟩) (fun j : Fin N' ↦ v j + dist b (s j))
        have hle := Finset.univ.inf'_le (fun k : Fin N' ↦ v k + dist a (s k)) hj
        linarith [dist_triangle a b (s j), hmin]
      exact ⟨h1 x y, by simpa [dist_comm y x] using h1 y x⟩
    exact continuous_const.max (continuous_const.min hinf_lip.continuous)
  let gBCF (v : Fin N' → ℝ) : X →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨gFun v, hg_cont v⟩ 2 fun x y ↦ by
      change |gFun v x - gFun v y| ≤ 2
      have hbd (z : X) : -1 ≤ gFun v z ∧ gFun v z ≤ 1 :=
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      rw [abs_sub_le_iff]
      constructor <;> linarith [hbd x, hbd y]
  have hg_ev_all : ∀ᶠ i in l, ∀ v ∈ V,
      |∫ x, gBCF v x ∂(μs i : Measure X) - ∫ x, gBCF v x ∂(μ : Measure X)| < r := by
    rw [eventually_all_finset]
    intro v _
    have ht :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (gBCF v)).continuousAt
        |>.tendsto.comp hweak
    exact (ht.eventually (Metric.ball_mem_nhds _ hr)).mono fun i hi ↦ by
      simpa [Real.dist_eq] using hi
  refine (hμs_Gc_ev.and hg_ev_all).mono fun i ⟨hi_Gc, hi_net⟩ φ hφ_lip hφ_bd ↦ ?_
  obtain ⟨v, hv_mem, hv_close⟩ := hV (fun j ↦ φ (s j)) (fun j ↦ hφ_bd (s j))
  have hg_bound (x : X) : |gBCF v x| ≤ 1 :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp (a b : ℝ) (hb : |b| ≤ 1) : |max (-1) (min 1 a) - b| ≤ |a - b| := by
    have hb' := abs_le.mp hb
    have ha := abs_le.mp (le_rfl : |a - b| ≤ |a - b|)
    rw [abs_sub_le_iff]
    constructor
    · by_cases h1 : a ≤ 1
      · rw [min_eq_right h1]
        rcases le_total (-1) a with h2 | h2
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left h2]; linarith [abs_nonneg (a - b)]
      · rw [min_eq_left (le_of_not_ge h1), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
        linarith [abs_nonneg (a - b)]
    · by_cases h1 : -1 ≤ min 1 a
      · rw [max_eq_right h1]
        rcases le_total a 1 with h2 | h2
        · rw [min_eq_right h2]; linarith
        · rw [min_eq_left h2]; linarith [abs_nonneg (a - b)]
      · rw [max_eq_left (le_of_not_ge h1)]
        have hlt : min 1 a < -1 := lt_of_not_ge h1
        have ha_lt : a < -1 := by
          by_cases h2 : a ≤ 1
          · rwa [min_eq_right h2] at hlt
          · rw [min_eq_left (le_of_not_ge h2)] at hlt; linarith
        linarith [abs_nonneg (a - b)]
  have happrox_G (x : X) (hx : x ∈ G) : |gBCF v x - φ x| ≤ 3 * r := by
    simp only [G, Set.mem_iUnion, Metric.mem_ball] at hx
    obtain ⟨j, hj⟩ := hx
    let h_val := Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN'_pos⟩⟩) (fun k : Fin N' ↦ v k + dist x (s k))
    have hlow : φ x - r ≤ h_val := by
      refine Finset.le_inf' _ _ fun k _ ↦ ?_
      have hlip : φ x - φ (s k) ≤ dist x (s k) := by
        have := hφ_lip.dist_le_mul x (s k)
        rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
        exact (le_abs_self _).trans this
      have hvk := (abs_le.mp (hv_close k).le).2
      linarith
    have hup : h_val ≤ φ x + 3 * r := by
      have hle := Finset.univ.inf'_le (fun k : Fin N' ↦ v k + dist x (s k)) (Finset.mem_univ j)
      have hlip : φ (s j) - φ x ≤ dist x (s j) := by
        have := hφ_lip.dist_le_mul (s j) x
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm] at this
        exact (le_abs_self _).trans this
      have hvj := (abs_le.mp (hv_close j).le).1
      dsimp only [h_val]
      linarith
    exact (hclamp h_val (φ x) (hφ_bd x)).trans (abs_le.mpr ⟨by linarith, by linarith⟩)
  have herr_measure (ρ : Measure X) [IsProbabilityMeasure ρ] (hρ_Gc : ρ.real Gᶜ < r) :
      |∫ x, φ x ∂ρ - ∫ x, gBCF v x ∂ρ| ≤ 5 * r := by
    have hφ_int : Integrable φ ρ :=
      Integrable.of_bound hφ_lip.continuous.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact hφ_bd x)
    have hbound_pt (x : X) : |gBCF v x - φ x| ≤
        Set.indicator G (fun _ ↦ 3 * r) x + Set.indicator Gᶜ (fun _ ↦ 2) x := by
      by_cases hx : x ∈ G
      · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx),
          add_zero]
        exact happrox_G x hx
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx), zero_add]
        have := abs_sub (gBCF v x) (φ x)
        linarith [hg_bound x, hφ_bd x]
    have h1_int : Integrable (Set.indicator G (fun _ ↦ 3 * r)) ρ :=
      (integrable_const (3 * r)).indicator hG_meas
    have h2_int : Integrable (Set.indicator Gᶜ (fun _ ↦ (2 : ℝ))) ρ :=
      (integrable_const (2 : ℝ)).indicator hG_meas.compl
    rw [abs_sub_comm, ← integral_sub ((gBCF v).integrable ρ) hφ_int]
    calc |∫ x, (gBCF v x - φ x) ∂ρ|
        ≤ ∫ x, |gBCF v x - φ x| ∂ρ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x ↦ gBCF v x - φ x) (μ := ρ)
      _ ≤ ∫ x, (Set.indicator G (fun _ ↦ 3 * r) x + Set.indicator Gᶜ (fun _ ↦ 2) x) ∂ρ :=
          integral_mono (((gBCF v).integrable ρ).sub hφ_int).abs (h1_int.add h2_int) hbound_pt
      _ = 3 * r * ρ.real G + 2 * ρ.real Gᶜ := by
          rw [integral_add h1_int h2_int, integral_indicator_const _ hG_meas,
            integral_indicator_const _ hG_meas.compl, smul_eq_mul, smul_eq_mul, mul_comm (ρ.real G),
            mul_comm (ρ.real Gᶜ)]
      _ ≤ 3 * r * 1 + 2 * r := by
          have hG1 : ρ.real G ≤ 1 := by
            have huniv : ρ.real Set.univ = 1 := by simp [Measure.real_def]
            exact huniv ▸ measureReal_mono (Set.subset_univ G)
          nlinarith
      _ = 5 * r := by ring
  have herr_i := herr_measure (μs i : Measure X) hi_Gc
  have herr_μ := herr_measure (μ : Measure X) hμ_Gc
  have hnet := hi_net v hv_mem
  have htri : |∫ x, φ x ∂(μs i : Measure X) - ∫ x, φ x ∂(μ : Measure X)| ≤
      |∫ x, φ x ∂(μs i : Measure X) - ∫ x, gBCF v x ∂(μs i : Measure X)| +
      |∫ x, gBCF v x ∂(μs i : Measure X) - ∫ x, gBCF v x ∂(μ : Measure X)| +
      |∫ x, gBCF v x ∂(μ : Measure X) - ∫ x, φ x ∂(μ : Measure X)| := by
    calc |∫ x, φ x ∂(μs i : Measure X) - ∫ x, φ x ∂(μ : Measure X)|
        = |(∫ x, φ x ∂(μs i : Measure X) - ∫ x, gBCF v x ∂(μs i : Measure X)) +
            ((∫ x, gBCF v x ∂(μs i : Measure X) - ∫ x, gBCF v x ∂(μ : Measure X)) +
              (∫ x, gBCF v x ∂(μ : Measure X) - ∫ x, φ x ∂(μ : Measure X)))| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ = _ := by ring
  rw [abs_sub_comm (∫ x, gBCF v x ∂(μ : Measure X)) (∫ x, φ x ∂(μ : Measure X))] at htri
  have hr_sum : 5 * r + r + 5 * r < ε := by dsimp [r]; linarith
  linarith

/-- Weak convergence implies convergence to `0` of the bounded-metric transport cost
`⨅ π, ∫⁻ z, ENNReal.ofReal (min (dist z.1 z.2) 1) ∂π`. -/
theorem tendsto_boundedMin_cost_of_tendsto_weak
    [SecondCountableTopology X] {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hweak : Tendsto μs l (𝓝 μ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ π : Measure (X × X),
      IsCoupling π (μs i : Measure X) (μ : Measure X) ∧
      (∫⁻ z, ENNReal.ofReal (min (dist z.1 z.2) 1) ∂π) < ENNReal.ofReal ε := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  let o : X := Classical.arbitrary X
  refine (tendsto_integral_uniform_bounded_oneLipschitz_of_tendsto_weak hweak hε).mono
    fun i hi ↦ ?_
  obtain ⟨u, v, huv, heq⟩ :=
    OptimizationDynamics.exists_optimal_bounded_lipschitz_potentials
      (μs i : Measure X) (μ : Measure X) (c := fun z : X × X ↦ min (dist z.1 z.2) 1)
      (L := 1) (M := 1)
      (fun z ↦ ⟨le_min dist_nonneg zero_le_one, min_le_right _ _⟩)
      lipschitzWith_boundedMin_cost
  let φ0 (x : X) : ℝ := sInf (Set.range fun y : X ↦ min (dist x y) 1 - v y)
  have hbdd (x : X) : BddBelow (Set.range fun y : X ↦ min (dist x y) 1 - v y) := by
    refine ⟨-(‖v‖), ?_⟩
    rintro _ ⟨y, rfl⟩
    have hv := v.norm_coe_le_norm y
    rw [Real.norm_eq_abs] at hv
    linarith [le_min (dist_nonneg (x := x) (y := y)) zero_le_one, (abs_le.mp hv).2]
  have hφ0_lip (x x' : X) : |φ0 x - φ0 x'| ≤ min (dist x x') 1 := by
    rw [abs_sub_le_iff]
    have h1 (a b : X) : φ0 a - φ0 b ≤ min (dist a b) 1 := by
      suffices h : φ0 a - min (dist a b) 1 ≤ φ0 b by linarith
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨y, rfl⟩
      have hle := csInf_le (hbdd a) ⟨y, rfl⟩
      change φ0 a ≤ min (dist a y) 1 - v y at hle
      linarith [min_dist_one_triangle a b y]
    exact ⟨h1 x x', by simpa [dist_comm x' x] using h1 x' x⟩
  let φ (x : X) : ℝ := φ0 x - φ0 o
  have hφ_lip : LipschitzWith 1 φ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x x'
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    simpa [φ] using (hφ0_lip x x').trans (min_le_left _ _)
  have hφ_bd (x : X) : |φ x| ≤ 1 := by
    simpa [φ] using (hφ0_lip x o).trans (min_le_right _ _)
  have hφ_int_i : Integrable φ (μs i : Measure X) :=
    Integrable.of_bound hφ_lip.continuous.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact hφ_bd x)
  have hφ_int_μ : Integrable φ (μ : Measure X) :=
    Integrable.of_bound hφ_lip.continuous.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact hφ_bd x)
  have hu_le (x : X) : u x ≤ φ0 x := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    linarith [huv x y]
  have hv_le (y : X) : v y ≤ -φ0 y := by
    have hle := csInf_le (hbdd y) ⟨y, rfl⟩
    change φ0 y ≤ min (dist y y) 1 - v y at hle
    rw [dist_self, min_eq_left zero_le_one, zero_sub] at hle
    linarith
  have hsum_le : ∫ x, u x ∂(μs i : Measure X) + ∫ y, v y ∂(μ : Measure X) ≤
      ∫ x, φ x ∂(μs i : Measure X) - ∫ y, φ y ∂(μ : Measure X) := by
    have hφ0_eq : φ0 = fun x ↦ φ x + φ0 o := by
      funext x; dsimp [φ]; ring
    have hφ0_int_i : Integrable φ0 (μs i : Measure X) := by
      rw [hφ0_eq]; exact hφ_int_i.add (integrable_const (φ0 o))
    have hφ0_int_μ : Integrable φ0 (μ : Measure X) := by
      rw [hφ0_eq]; exact hφ_int_μ.add (integrable_const (φ0 o))
    have h1 := integral_mono (u.integrable _) hφ0_int_i hu_le
    have h2 := integral_mono (v.integrable _) hφ0_int_μ.neg hv_le
    have hshift_i : ∫ x, φ x ∂(μs i : Measure X) = ∫ x, φ0 x ∂(μs i : Measure X) - φ0 o := by
      simp [φ, integral_sub hφ0_int_i (integrable_const _)]
    have hshift_μ : ∫ y, φ y ∂(μ : Measure X) = ∫ y, φ0 y ∂(μ : Measure X) - φ0 o := by
      simp [φ, integral_sub hφ0_int_μ (integrable_const _)]
    simp only [Pi.neg_apply, integral_neg] at h2
    linarith
  have hinf_lt : (⨅ (π : Measure (X × X)) (_ : IsCoupling π (μs i : Measure X) (μ : Measure X)),
      ∫⁻ z, ENNReal.ofReal (min (dist z.1 z.2) 1) ∂π) < ENNReal.ofReal ε := by
    rw [heq]
    have hlt_real : ∫ x, u x ∂(μs i : Measure X) + ∫ y, v y ∂(μ : Measure X) < ε :=
      hsum_le.trans_lt ((le_abs_self _).trans_lt (hi φ hφ_lip hφ_bd))
    exact ENNReal.ofReal_lt_ofReal_iff hε |>.mpr hlt_real
  rcases iInf_lt_iff.mp hinf_lt with ⟨π, hπ⟩
  rcases iInf_lt_iff.mp hπ with ⟨hπc, hπv⟩
  exact ⟨π, hπc, hπv⟩

end UniformWeakBoundedLipschitz

section WpConvergenceEquivalence

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
private lemma dist_rpow_split_le {p : ℝ} (hp : 1 ≤ p) {o : X} {δ R : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hR : 0 < R) (tent : X → ℝ)
    (htent_zero : ∀ z, (2 * R ^ p) ^ (1 / p) ≤ dist z o → tent z = 0)
    (htent_le : ∀ z, tent z ≤ dist z o ^ p) (x y : X) :
    let Rt := (2 * R ^ p) ^ (1 / p)
    dist x y ^ p ≤ δ ^ p + ((2 * Rt) ^ p / δ) * min (dist x y) 1 +
      (2 : ℝ) ^ (p + 1) * ((dist x o ^ p - tent x) + (dist y o ^ p - tent y)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  intro Rt
  have hRt_pow : Rt ^ p = 2 * R ^ p := by
    dsimp [Rt]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hRt_pos : 0 < Rt := Real.rpow_pos_of_pos (by positivity) _
  have htail_nonneg (z : X) : 0 ≤ dist z o ^ p - tent z := sub_nonneg.mpr (htent_le z)
  have h1_nonneg : 0 ≤ δ ^ p := Real.rpow_nonneg hδ0.le p
  have h2_nonneg : 0 ≤ ((2 * Rt) ^ p / δ) * min (dist x y) 1 :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) p) hδ0.le)
      (le_min dist_nonneg zero_le_one)
  have h3_nonneg : 0 ≤ (2 : ℝ) ^ (p + 1) * ((dist x o ^ p - tent x) + (dist y o ^ p - tent y)) :=
    mul_nonneg (by positivity) (add_nonneg (htail_nonneg x) (htail_nonneg y))
  by_cases hxy : dist x y < δ
  · have hle : dist x y ^ p ≤ δ ^ p := Real.rpow_le_rpow dist_nonneg hxy.le hp0.le
    linarith
  · have hxy_ge : δ ≤ dist x y := le_of_not_gt hxy
    by_cases hball : dist x o < Rt ∧ dist y o < Rt
    · have htri : dist x y ≤ 2 * Rt := by
        linarith [dist_triangle x o y, dist_comm o y]
      have hpow : dist x y ^ p ≤ (2 * Rt) ^ p := Real.rpow_le_rpow dist_nonneg htri hp0.le
      have hmin : δ ≤ min (dist x y) 1 := le_min hxy_ge hδ1
      have hdiv : 1 ≤ min (dist x y) 1 / δ := (one_le_div hδ0).mpr hmin
      have hmid : (2 * Rt) ^ p ≤ ((2 * Rt) ^ p / δ) * min (dist x y) 1 := by
        calc (2 * Rt) ^ p = (2 * Rt) ^ p * 1 := (mul_one _).symm
          _ ≤ (2 * Rt) ^ p * (min (dist x y) 1 / δ) :=
              mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg (by positivity) p)
          _ = ((2 * Rt) ^ p / δ) * min (dist x y) 1 := by ring
      linarith
    · have htwo_pow : dist x y ^ p ≤ (2 : ℝ) ^ p * (dist x o ^ p + dist y o ^ p) := by
        have htri : dist x y ≤ 2 * max (dist x o) (dist y o) := by
          have := dist_triangle x o y
          rw [dist_comm o y] at this
          linarith [le_max_left (dist x o) (dist y o), le_max_right (dist x o) (dist y o)]
        calc dist x y ^ p ≤ (2 * max (dist x o) (dist y o)) ^ p :=
              Real.rpow_le_rpow dist_nonneg htri hp0.le
          _ = (2 : ℝ) ^ p * max (dist x o) (dist y o) ^ p :=
              Real.mul_rpow (by positivity) (le_trans dist_nonneg (le_max_left _ _))
          _ ≤ (2 : ℝ) ^ p * (dist x o ^ p + dist y o ^ p) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases le_total (dist x o) (dist y o) with h | h
              · rw [max_eq_right h]; linarith [Real.rpow_nonneg (dist_nonneg (x := x) (y := o)) p]
              · rw [max_eq_left h]; linarith [Real.rpow_nonneg (dist_nonneg (x := y) (y := o)) p]
      have htail_dom : dist x o ^ p + dist y o ^ p ≤
          2 * ((dist x o ^ p - tent x) + (dist y o ^ p - tent y)) := by
        rcases not_and_or.mp hball with hx | hy
        · have hx_ge : Rt ≤ dist x o := le_of_not_gt hx
          have htx : tent x = 0 := htent_zero x hx_ge
          rw [htx, sub_zero]
          by_cases hy_ge : Rt ≤ dist y o
          · rw [htent_zero y hy_ge, sub_zero]
            linarith [Real.rpow_nonneg (dist_nonneg (x := x) (y := o)) p,
              Real.rpow_nonneg (dist_nonneg (x := y) (y := o)) p]
          · have hy_lt : dist y o < Rt := lt_of_not_ge hy_ge
            have hy_le : dist y o ^ p ≤ dist x o ^ p :=
              Real.rpow_le_rpow dist_nonneg (hy_lt.le.trans hx_ge) hp0.le
            linarith [htail_nonneg y]
        · have hy_ge : Rt ≤ dist y o := le_of_not_gt hy
          have hty : tent y = 0 := htent_zero y hy_ge
          rw [hty, sub_zero]
          by_cases hx_ge : Rt ≤ dist x o
          · rw [htent_zero x hx_ge, sub_zero]
            linarith [Real.rpow_nonneg (dist_nonneg (x := x) (y := o)) p,
              Real.rpow_nonneg (dist_nonneg (x := y) (y := o)) p]
          · have hx_lt : dist x o < Rt := lt_of_not_ge hx_ge
            have hx_le : dist x o ^ p ≤ dist y o ^ p :=
              Real.rpow_le_rpow dist_nonneg (hx_lt.le.trans hy_ge) hp0.le
            linarith [htail_nonneg x]
      have hp1 : (2 : ℝ) ^ (p + 1) = (2 : ℝ) ^ p * 2 := by
        rw [Real.rpow_add (by positivity), Real.rpow_one]
      have h3 : dist x y ^ p ≤
          (2 : ℝ) ^ (p + 1) * ((dist x o ^ p - tent x) + (dist y o ^ p - tent y)) := by
        rw [hp1, mul_assoc]
        exact htwo_pow.trans (mul_le_mul_of_nonneg_left htail_dom (by positivity))
      linarith

/-- **Backward direction of `23.01` (`[villani2009]`, Theorem 6.9).** Weak convergence together
with convergence of `p`-th moments about `o` implies `WassersteinPProbability p o` convergence
for every `1 ≤ p < ∞` along arbitrary filters on any second-countable Borel metric space. -/
theorem tendsto_wassersteinP_of_tendsto_weak_and_moment
    [SecondCountableTopology X] [StandardBorelSpace X] {p : ℝ} {o : X} [hp : Fact (1 ≤ p)]
    {ι : Type*} {l : Filter ι}
    {μs : ι → WassersteinPProbability p o} {μ : WassersteinPProbability p o}
    (hweak : Tendsto (fun i ↦ (μs i).toProbabilityMeasure) l (𝓝 μ.toProbabilityMeasure))
    (hmom : Tendsto (fun i ↦ ∫ x, dist x o ^ p ∂((μs i).toProbabilityMeasure : Measure X)) l
      (𝓝 (∫ x, dist x o ^ p ∂(μ.toProbabilityMeasure : Measure X)))) :
    Tendsto μs l (𝓝 μ) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ε₀ : ℝ := ε ^ p / 4
  have hε₀ : 0 < ε₀ := by positivity
  let μm : Measure X := (μ.toProbabilityMeasure : Measure X)
  have h_integrable (ν : WassersteinPProbability p o) :
      Integrable (fun x : X ↦ dist x o ^ p) (ν.toProbabilityMeasure : Measure X) := by
    refine ⟨(by fun_prop : Measurable (fun x : X ↦ dist x o ^ p)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg _)]
    have heq : (fun x : X ↦ ENNReal.ofReal (dist x o ^ p)) = fun x ↦ edist x o ^ p := by
      funext x
      rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0.le, edist_dist]
    rw [heq]
    exact ν.finiteMoment
  have hμ_int : Integrable (fun x : X ↦ dist x o ^ p) μm := h_integrable μ
  let tent (R : ℝ) (x : X) : ℝ := max 0 (min (dist x o ^ p) (2 * R ^ p - dist x o ^ p))
  have htent_cont (R : ℝ) : Continuous (tent R) := by
    have hpow : Continuous (fun x : X ↦ dist x o ^ p) :=
      (continuous_id.dist continuous_const).rpow_const (fun _ ↦ Or.inr hp0.le)
    exact continuous_const.max (hpow.min (continuous_const.sub hpow))
  have htent_range (R : ℝ) (hR : 0 ≤ R) (x : X) : 0 ≤ tent R x ∧ tent R x ≤ dist x o ^ p := by
    refine ⟨le_max_left _ _, max_le (Real.rpow_nonneg dist_nonneg p) (min_le_left _ _)⟩
  have htent_bd (R : ℝ) (hR : 0 ≤ R) (x : X) : |tent R x| ≤ R ^ p := by
    have h0 : 0 ≤ tent R x := (htent_range R hR x).1
    rw [abs_of_nonneg h0]
    refine max_le (Real.rpow_nonneg hR p) ?_
    rcases le_total (dist x o ^ p) (R ^ p) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have htent_zero (R : ℝ) (hR : 0 < R) (z : X) (hz : (2 * R ^ p) ^ (1 / p) ≤ dist z o) :
      tent R z = 0 := by
    have hpow : 2 * R ^ p ≤ dist z o ^ p := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) (1 / p)) hz hp0.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one] at this
    change max 0 (min (dist z o ^ p) (2 * R ^ p - dist z o ^ p)) = 0
    rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]
  have htent_lim (x : X) :
      Tendsto (fun n : ℕ ↦ dist x o ^ p - tent ((n : ℝ) + 1) x) atTop (𝓝 0) := by
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (dist x o ^ p)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀ + 1, fun n hn ↦ ?_⟩)
    have hn_ge : dist x o ^ p ≤ (n : ℝ) + 1 := by
      have : (n₀ : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
      linarith
    have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hpow_ge : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ p := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1n hp.out
    have hleR : dist x o ^ p ≤ ((n : ℝ) + 1) ^ p := hn_ge.trans hpow_ge
    have h2R : dist x o ^ p ≤ 2 * ((n : ℝ) + 1) ^ p - dist x o ^ p := by linarith
    change 0 = dist x o ^ p - max 0 (min (dist x o ^ p) (2 * ((n : ℝ) + 1) ^ p - dist x o ^ p))
    rw [min_eq_left h2R, max_eq_right (Real.rpow_nonneg dist_nonneg p), sub_self]
  have htent_dom_meas (n : ℕ) :
      AEStronglyMeasurable (fun x : X ↦ dist x o ^ p - tent ((n : ℝ) + 1) x) μm :=
    hμ_int.aestronglyMeasurable.sub (htent_cont _).aestronglyMeasurable
  have htent_dom_bound (n : ℕ) (x : X) :
      ‖dist x o ^ p - tent ((n : ℝ) + 1) x‖ ≤ dist x o ^ p := by
    have hnonneg : 0 ≤ dist x o ^ p - tent ((n : ℝ) + 1) x :=
      sub_nonneg.mpr (htent_range _ (by positivity) x).2
    rw [Real.norm_of_nonneg hnonneg]
    linarith [(htent_range ((n : ℝ) + 1) (by positivity) x).1]
  have htent_tend : Tendsto (fun n : ℕ ↦
      ∫ x, (dist x o ^ p - tent ((n : ℝ) + 1) x) ∂μm) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun x : X ↦ dist x o ^ p)
      htent_dom_meas hμ_int (fun n ↦ ae_of_all _ (htent_dom_bound n)) (ae_of_all _ htent_lim)
  let η_tail : ℝ := ε₀ / (8 * (2 : ℝ) ^ (p + 1))
  have hη_tail : 0 < η_tail := by positivity
  obtain ⟨N, hN_tail⟩ := (htent_tend.eventually (eventually_lt_nhds hη_tail)).exists
  let R : ℝ := (N : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  let tentBCF : X →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨tent R, htent_cont R⟩ (R ^ p) fun x y ↦ by
      change |tent R x - tent R y| ≤ R ^ p
      rw [abs_sub_le_iff]
      have hx0 := (htent_range R hR_pos.le x).1
      have hy0 := (htent_range R hR_pos.le y).1
      have hx1 : tent R x ≤ R ^ p := by
        have := abs_le.mp (htent_bd R hR_pos.le x)
        exact this.2
      have hy1 : tent R y ≤ R ^ p := by
        have := abs_le.mp (htent_bd R hR_pos.le y)
        exact this.2
      constructor <;> linarith
  have htent_weak : Tendsto (fun i ↦ ∫ x, tent R x ∂((μs i).toProbabilityMeasure : Measure X))
      l (𝓝 (∫ x, tent R x ∂μm)) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction tentBCF).continuousAt
      |>.tendsto.comp hweak
  have hdiff_tend : Tendsto (fun i ↦
      ∫ x, (dist x o ^ p - tent R x) ∂((μs i).toProbabilityMeasure : Measure X))
      l (𝓝 (∫ x, (dist x o ^ p - tent R x) ∂μm)) := by
    have heq (ν : WassersteinPProbability p o) :
        ∫ x, (dist x o ^ p - tent R x) ∂(ν.toProbabilityMeasure : Measure X) =
          ∫ x, dist x o ^ p ∂(ν.toProbabilityMeasure : Measure X) -
          ∫ x, tent R x ∂(ν.toProbabilityMeasure : Measure X) :=
      integral_sub (h_integrable ν) (tentBCF.integrable _)
    have h1 : (fun i ↦ ∫ x, (dist x o ^ p - tent R x) ∂((μs i).toProbabilityMeasure : Measure X)) =
        fun i ↦ ∫ x, dist x o ^ p ∂((μs i).toProbabilityMeasure : Measure X) -
          ∫ x, tent R x ∂((μs i).toProbabilityMeasure : Measure X) :=
      funext fun i ↦ heq (μs i)
    have h2 : ∫ x, (dist x o ^ p - tent R x) ∂μm =
        ∫ x, dist x o ^ p ∂μm - ∫ x, tent R x ∂μm := heq μ
    rw [h1, h2]
    exact hmom.sub htent_weak
  have htail_i_ev : ∀ᶠ i in l,
      ∫ x, (dist x o ^ p - tent R x) ∂((μs i).toProbabilityMeasure : Measure X) < η_tail :=
    hdiff_tend.eventually (eventually_lt_nhds hN_tail)
  let δ : ℝ := min 1 ((ε₀ / 4) ^ (1 / p))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_pow : δ ^ p ≤ ε₀ / 4 := by
    have h1 : δ ≤ (ε₀ / 4) ^ (1 / p) := min_le_right _ _
    have hpow := Real.rpow_le_rpow hδ_pos.le h1 hp0.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
  let Rt : ℝ := (2 * R ^ p) ^ (1 / p)
  have hRt_pos : 0 < Rt := Real.rpow_pos_of_pos (by positivity) _
  let η_w : ℝ := (ε₀ / 4) * δ / ((2 * Rt) ^ p + 1)
  have hη_w : 0 < η_w := by positivity
  have hweak_ev := tendsto_boundedMin_cost_of_tendsto_weak hweak hη_w
  refine (htail_i_ev.and hweak_ev).mono fun i ⟨hi_tail, π, hπ, hπ_min⟩ ↦ ?_
  let μim : Measure X := ((μs i).toProbabilityMeasure : Measure X)
  let : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hmin_meas : Measurable (fun z : X × X ↦ min (dist z.1 z.2) 1) :=
    ((continuous_fst.dist continuous_snd).min continuous_const).measurable
  have hmin_int : Integrable (fun z : X × X ↦ min (dist z.1 z.2) 1) π :=
    Integrable.of_bound hmin_meas.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (le_min dist_nonneg zero_le_one)]; exact min_le_right _ _)
  have hmin_real_lt : ∫ z : X × X, min (dist z.1 z.2) 1 ∂π < η_w := by
    rw [← ofReal_integral_eq_lintegral_ofReal hmin_int
      (ae_of_all _ fun _ ↦ le_min dist_nonneg zero_le_one)] at hπ_min
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hπ_min
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ le_min dist_nonneg zero_le_one),
      ENNReal.toReal_ofReal hη_w.le] at this
  have hdist_p_int : Integrable (fun z : X × X ↦ dist z.1 z.2 ^ p) π := by
    have h1 : Integrable (fun z : X × X ↦ dist z.1 o ^ p) π :=
      (hπ.map_fst ▸ h_integrable (μs i)).comp_measurable measurable_fst
    have h2 : Integrable (fun z : X × X ↦ dist z.2 o ^ p) π :=
      (hπ.map_snd ▸ h_integrable μ).comp_measurable measurable_snd
    refine Integrable.mono' ((h1.add h2).const_mul ((2 : ℝ) ^ p))
      ((continuous_fst.dist continuous_snd).rpow_const (fun _ ↦ Or.inr hp0.le)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg p)]
    have htri : dist z.1 z.2 ≤ 2 * max (dist z.1 o) (dist z.2 o) := by
      have := dist_triangle z.1 o z.2
      rw [dist_comm o z.2] at this
      linarith [le_max_left (dist z.1 o) (dist z.2 o), le_max_right (dist z.1 o) (dist z.2 o)]
    calc dist z.1 z.2 ^ p ≤ (2 * max (dist z.1 o) (dist z.2 o)) ^ p :=
          Real.rpow_le_rpow dist_nonneg htri hp0.le
      _ = (2 : ℝ) ^ p * max (dist z.1 o) (dist z.2 o) ^ p :=
          Real.mul_rpow (by positivity) (le_trans dist_nonneg (le_max_left _ _))
      _ ≤ (2 : ℝ) ^ p * (dist z.1 o ^ p + dist z.2 o ^ p) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total (dist z.1 o) (dist z.2 o) with h | h
          · rw [max_eq_right h]; linarith [Real.rpow_nonneg (dist_nonneg (x := z.1) (y := o)) p]
          · rw [max_eq_left h]; linarith [Real.rpow_nonneg (dist_nonneg (x := z.2) (y := o)) p]
  have htail_diff_int (ν : WassersteinPProbability p o) :
      Integrable (fun x : X ↦ dist x o ^ p - tent R x) (ν.toProbabilityMeasure : Measure X) :=
    (h_integrable ν).sub (tentBCF.integrable _)
  have htail_π1 : Integrable (fun z : X × X ↦ dist z.1 o ^ p - tent R z.1) π :=
    (hπ.map_fst ▸ htail_diff_int (μs i)).comp_measurable measurable_fst
  have htail_π2 : Integrable (fun z : X × X ↦ dist z.2 o ^ p - tent R z.2) π :=
    (hπ.map_snd ▸ htail_diff_int μ).comp_measurable measurable_snd
  have htail_eq1 : ∫ z : X × X, (dist z.1 o ^ p - tent R z.1) ∂π =
      ∫ x, (dist x o ^ p - tent R x) ∂μim := by
    have h := integral_map (φ := Prod.fst) (μ := π) measurable_fst.aemeasurable
      (by rw [hπ.map_fst]; exact (htail_diff_int (μs i)).aestronglyMeasurable)
    rw [hπ.map_fst] at h
    exact h.symm
  have htail_eq2 : ∫ z : X × X, (dist z.2 o ^ p - tent R z.2) ∂π =
      ∫ y, (dist y o ^ p - tent R y) ∂μm := by
    have h := integral_map (φ := Prod.snd) (μ := π) measurable_snd.aemeasurable
      (by rw [hπ.map_snd]; exact (htail_diff_int μ).aestronglyMeasurable)
    rw [hπ.map_snd] at h
    exact h.symm
  have hsplit_int : ∫ z : X × X, dist z.1 z.2 ^ p ∂π ≤
      δ ^ p + ((2 * Rt) ^ p / δ) * (∫ z : X × X, min (dist z.1 z.2) 1 ∂π) +
        (2 : ℝ) ^ (p + 1) * ((∫ x, (dist x o ^ p - tent R x) ∂μim) +
          (∫ y, (dist y o ^ p - tent R y) ∂μm)) := by
    let rhs : X × X → ℝ := fun z ↦
      δ ^ p + ((2 * Rt) ^ p / δ) * min (dist z.1 z.2) 1 +
        (2 : ℝ) ^ (p + 1) * ((dist z.1 o ^ p - tent R z.1) + (dist z.2 o ^ p - tent R z.2))
    have hrhs_int : Integrable rhs π :=
      ((integrable_const (δ ^ p)).add (hmin_int.const_mul _)).add
        ((htail_π1.add htail_π2).const_mul _)
    have hm := integral_mono hdist_p_int hrhs_int fun z ↦
      dist_rpow_split_le hp.out hδ_pos hδ_le_one hR_pos (tent R) (htent_zero R hR_pos)
        (fun w ↦ (htent_range R hR_pos.le w).2) z.1 z.2
    have hconst : ∫ _ : X × X, δ ^ p ∂π = δ ^ p := by simp
    have hadd1 := integral_add (integrable_const (δ ^ p)) (hmin_int.const_mul ((2 * Rt) ^ p / δ))
    have hadd2 := integral_add ((integrable_const (δ ^ p)).add
      (hmin_int.const_mul ((2 * Rt) ^ p / δ)))
      ((htail_π1.add htail_π2).const_mul ((2 : ℝ) ^ (p + 1)))
    have hadd3 := integral_add htail_π1 htail_π2
    simp only [Pi.add_apply] at hadd1 hadd2 hadd3
    calc ∫ z : X × X, dist z.1 z.2 ^ p ∂π ≤ ∫ z : X × X, rhs z ∂π := hm
      _ = δ ^ p + ((2 * Rt) ^ p / δ) * (∫ z : X × X, min (dist z.1 z.2) 1 ∂π) +
            (2 : ℝ) ^ (p + 1) * ((∫ x, (dist x o ^ p - tent R x) ∂μim) +
              (∫ y, (dist y o ^ p - tent R y) ∂μm)) := by
          dsimp [rhs]
          rw [hadd2, hadd1, hconst, integral_const_mul, integral_const_mul, hadd3,
            htail_eq1, htail_eq2]
  have hmid_bound : ((2 * Rt) ^ p / δ) * (∫ z : X × X, min (dist z.1 z.2) 1 ∂π) < ε₀ / 4 := by
    have hcoeff_nonneg : 0 ≤ (2 * Rt) ^ p / δ :=
      div_nonneg (Real.rpow_nonneg (by positivity) p) hδ_pos.le
    rcases eq_or_lt_of_le hcoeff_nonneg with h0 | hpos
    · rw [← h0, zero_mul]; positivity
    · calc ((2 * Rt) ^ p / δ) * (∫ z : X × X, min (dist z.1 z.2) 1 ∂π)
          < ((2 * Rt) ^ p / δ) * η_w := mul_lt_mul_of_pos_left hmin_real_lt hpos
        _ = (ε₀ / 4) * ((2 * Rt) ^ p / ((2 * Rt) ^ p + 1)) := by
            dsimp [η_w]; field_simp [hδ_pos.ne']
        _ ≤ (ε₀ / 4) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (div_le_one (by positivity : (0 : ℝ) < (2 * Rt) ^ p + 1)).mpr (by linarith)
        _ = ε₀ / 4 := mul_one _
  have htail_sum_bound : (2 : ℝ) ^ (p + 1) * ((∫ x, (dist x o ^ p - tent R x) ∂μim) +
      (∫ y, (dist y o ^ p - tent R y) ∂μm)) < ε₀ / 4 := by
    calc (2 : ℝ) ^ (p + 1) * ((∫ x, (dist x o ^ p - tent R x) ∂μim) +
          (∫ y, (dist y o ^ p - tent R y) ∂μm))
        < (2 : ℝ) ^ (p + 1) * (η_tail + η_tail) :=
          mul_lt_mul_of_pos_left (add_lt_add hi_tail hN_tail) (by positivity)
      _ = ε₀ / 4 := by dsimp [η_tail]; field_simp; ring
  have hcost_real_lt : ∫ z : X × X, dist z.1 z.2 ^ p ∂π < ε ^ p := by
    dsimp [ε₀] at hδ_pow hmid_bound htail_sum_bound
    have hεp : 0 < ε ^ p := by positivity
    linarith
  have hcost_edist_lt : wassersteinPCost p μim μm < ENNReal.ofReal (ε ^ p) := by
    refine (wassersteinPCost_le_lintegral hπ).trans_lt ?_
    have hlin : (∫⁻ z : X × X, edist z.1 z.2 ^ p ∂π) =
        ENNReal.ofReal (∫ z : X × X, dist z.1 z.2 ^ p ∂π) := by
      rw [ofReal_integral_eq_lintegral_ofReal hdist_p_int
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg dist_nonneg p)]
      refine lintegral_congr fun z ↦ ?_
      rw [edist_dist, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0.le]
    rw [hlin]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hcost_real_lt
  have hedist_lt : edist (μs i) μ < ENNReal.ofReal ε := by
    rw [WassersteinPProbability.edist_eq]
    unfold wassersteinPEDist
    calc wassersteinPCost p μim μm ^ (1 / p)
        < ENNReal.ofReal (ε ^ p) ^ (1 / p) :=
          ENNReal.rpow_lt_rpow hcost_edist_lt (one_div_pos.mpr hp0)
      _ = ENNReal.ofReal ε := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hε.le p) (one_div_nonneg.mpr hp0.le),
            ← Real.rpow_mul hε.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [dist_edist]
  have hto := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hedist_lt
  rwa [ENNReal.toReal_ofReal hε.le] at hto

/-- **Full convergence characterization in `W_p` (`1 ≤ p < ∞`) (`23.01`).** On any
second-countable Borel metric space, convergence in `WassersteinPProbability p o` is equivalent
to simultaneous weak convergence and convergence of the `p`-th moments about `o` (`[villani2009]`,
Theorem 6.9). This differs from `[villani2009]` by proving the equivalence for general filters on
second-countable Borel metric spaces without assuming Polish completeness or sequential filters. -/
@[main_result,
  cite villani2009 "Theorem 6.9 (Weak plus moment convergence in Wp)" (relation := adapted)]
theorem wassersteinP_tendsto_iff_weak_and_moment
    [SecondCountableTopology X] [StandardBorelSpace X] {p : ℝ} {o : X} [Fact (1 ≤ p)]
    {ι : Type*} {l : Filter ι}
    {μs : ι → WassersteinPProbability p o} {μ : WassersteinPProbability p o} :
    Tendsto μs l (𝓝 μ) ↔
      Tendsto (fun i ↦ (μs i).toProbabilityMeasure) l (𝓝 μ.toProbabilityMeasure) ∧
      Tendsto (fun i ↦ ∫ x, dist x o ^ p ∂((μs i).toProbabilityMeasure : Measure X)) l
        (𝓝 (∫ x, dist x o ^ p ∂(μ.toProbabilityMeasure : Measure X))) :=
  ⟨WassersteinPProbability.tendsto_weak_and_moment_of_tendsto,
    fun h ↦ tendsto_wassersteinP_of_tendsto_weak_and_moment h.1 h.2⟩

end WpConvergenceEquivalence

end ProbabilityTheory
