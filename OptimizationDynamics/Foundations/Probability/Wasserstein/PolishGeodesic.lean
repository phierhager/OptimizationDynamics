/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.LpMetric
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Selection
import OptimizationDynamics.Meta.Provenance

/-!
# Wasserstein-`p` Geodesics on General Polish and Geodesic Metric Spaces (`23.08`)

This module establishes the existence and constant-speed characterization of `W_p` (`1 ≤ p < ∞`)
geodesics (`[villani2009]`, Chapter 7, Theorem 7.21 / Corollary 7.22) at full metric-measure
generality:

* `HasMetricMidpoints`: metric spaces admitting at least one midpoint for every pair of points.
* `exists_measurable_midpoint_of_proper`: Kuratowski–Ryll–Nardzewski measurable selection
  produces a Borel-measurable midpoint selector on any `[ProperSpace X]` with
  `HasMetricMidpoints X`.
* `exists_measurable_geodesicSelector_of_proper`: dyadic iteration and complete-space limit extend
  the measurable midpoint selector to a Borel-measurable constant-speed geodesic selector
  `γ : X × X → unitInterval → X`.
* `exists_wassersteinP_geodesic_of_selector`: for any second-countable standard Borel metric
  space `(X, d)` with a measurable constant-speed geodesic selector `γ`, any `1 ≤ p < ∞`, and
  any `μ, ν : WassersteinPProbability p o`, pushing an optimal `W_p`-coupling along `γ · t`
  yields a constant-speed `W_p` geodesic `path : unitInterval → WassersteinPProbability p o`
  satisfying `path 0 = μ`, `path 1 = ν`, and `dist (path s) (path t) = |t - s| * dist μ ν`.
* `exists_wassersteinP_geodesic_of_proper` and `exists_wassersteinP_geodesic_normed`: direct
  instantiations for proper metric midpoint spaces and arbitrary separable Borel normed spaces
  (infinite-dimensional included).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology OptimizationDynamics
open scoped ENNReal NNReal unitInterval

namespace ProbabilityTheory

/-- A metric space `X` admits metric midpoints if every pair `(x, y)` has a point `m` at distance
`dist x y / 2` from both `x` and `y`. -/
class HasMetricMidpoints (X : Type*) [MetricSpace X] : Prop where
  exists_midpoint : ∀ x y : X, ∃ m : X, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2

instance (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : HasMetricMidpoints E where
  exists_midpoint x y := by
    refine ⟨((2 : ℝ)⁻¹) • (x + y), ?_, ?_⟩
    · rw [dist_eq_norm]
      have h : x - (2 : ℝ)⁻¹ • (x + y) = (2 : ℝ)⁻¹ • (x - y) := by
        rw [smul_add, smul_sub]
        module
      rw [h, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
      ring
    · rw [dist_eq_norm]
      have h : (2 : ℝ)⁻¹ • (x + y) - y = (2 : ℝ)⁻¹ • (x - y) := by
        rw [smul_add, smul_sub]
        module
      rw [h, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
      ring

section MeasurableMidpointSelector

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

private def midpointSet (p : X × X) : Set X :=
  {m : X | dist p.1 m = dist p.1 p.2 / 2 ∧ dist m p.2 = dist p.1 p.2 / 2}

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem isClosed_midpointSet (p : X × X) : IsClosed (midpointSet p) :=
  (isClosed_eq (continuous_const.dist continuous_id) continuous_const).inter
    (isClosed_eq (continuous_id.dist continuous_const) continuous_const)

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem isClosed_midpointSet_inter_isCompact {K : Set X} (hK : IsCompact K) :
    IsClosed {p : X × X | (midpointSet p ∩ K).Nonempty} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u p hu hlim
  choose m hm using hu
  obtain ⟨a, haK, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq fun n ↦ (hm n).2
  have huφ : Tendsto (u ∘ φ) atTop (𝓝 p) := hlim.comp hφ_mono.tendsto_atTop
  have h1_lim : Tendsto (fun n ↦ dist (u (φ n)).1 (m (φ n))) atTop (𝓝 (dist p.1 a)) :=
    (continuous_fst.comp continuous_fst).dist continuous_snd
      |>.continuousAt.tendsto.comp (huφ.prodMk_nhds hφ_lim)
  have h2_lim : Tendsto (fun n ↦ dist (m (φ n)) (u (φ n)).2) atTop (𝓝 (dist a p.2)) :=
    continuous_fst.dist (continuous_snd.comp continuous_snd)
      |>.continuousAt.tendsto.comp (hφ_lim.prodMk_nhds huφ)
  have hd_lim : Tendsto (fun n ↦ dist (u (φ n)).1 (u (φ n)).2 / 2) atTop (𝓝 (dist p.1 p.2 / 2)) :=
    ((continuous_fst.dist continuous_snd).div_const 2).continuousAt.tendsto.comp huφ
  have h1_eq : dist p.1 a = dist p.1 p.2 / 2 :=
    tendsto_nhds_unique h1_lim (hd_lim.congr fun n ↦ ((hm (φ n)).1.1).symm)
  have h2_eq : dist a p.2 = dist p.1 p.2 / 2 :=
    tendsto_nhds_unique h2_lim (hd_lim.congr fun n ↦ ((hm (φ n)).1.2).symm)
  exact ⟨a, ⟨h1_eq, h2_eq⟩, haK⟩

private theorem isEffrosMeasurable_midpointSet :
    OptimizationDynamics.Correspondence.IsEffrosMeasurable (midpointSet : X × X → Set X) := by
  intro U hU
  rcases isEmpty_or_nonempty X with hX | _
  · have he : {p : X × X | (midpointSet p ∩ U).Nonempty} = ∅ := by
      ext p
      exact isEmptyElim p.1
    rw [he]
    exact MeasurableSet.empty
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq X
  let ballKM (km : ℕ × ℕ) : Set X := Metric.closedBall (s km.1) (1 / (km.2 + 1 : ℝ))
  have hU_eq : U = ⋃ km : {km : ℕ × ℕ | ballKM km ⊆ U}, ballKM km.1 := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists]
    constructor
    · intro hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 3)
      have hm_lt : 1 / ((m : ℝ) + 1) < ε / 3 := by simpa [one_div] using hm
      obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hs x (1 / ((m : ℝ) + 1)) (by positivity)
      refine ⟨(k, m), fun z hz ↦ hball ?_, hk.le⟩
      rw [Metric.mem_ball]
      have hz' : dist z (s k) ≤ 1 / ((m : ℝ) + 1) := hz
      have hxk : dist (s k) x < 1 / ((m : ℝ) + 1) := by simpa [dist_comm] using hk
      linarith [dist_triangle z (s k) x]
    · rintro ⟨km, hsub, hx⟩
      exact hsub hx
  have heq : {p : X × X | (midpointSet p ∩ U).Nonempty} =
      ⋃ km : ℕ × ℕ, ⋃ (_ : ballKM km ⊆ U),
        {p : X × X | (midpointSet p ∩ ballKM km).Nonempty} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨m, hm_mid, hmU⟩
      rw [hU_eq] at hmU
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists] at hmU
      obtain ⟨km, hsub, hmem⟩ := hmU
      exact ⟨km, hsub, m, hm_mid, hmem⟩
    · rintro ⟨km, hsub, m, hm_mid, hmem⟩
      exact ⟨m, hm_mid, hsub hmem⟩
  rw [heq]
  refine MeasurableSet.iUnion fun km ↦ MeasurableSet.iUnion fun _ ↦ ?_
  exact (isClosed_midpointSet_inter_isCompact (isCompact_closedBall _ _)).measurableSet

/-- On any proper metric midpoint space, Kuratowski–Ryll–Nardzewski measurable selection
produces a Borel-measurable midpoint map `mid : X × X → X`. -/
theorem exists_measurable_midpoint_of_proper [HasMetricMidpoints X] :
    ∃ mid : X × X → X, Measurable mid ∧
      ∀ x y : X, dist x (mid (x, y)) = dist x y / 2 ∧ dist (mid (x, y)) y = dist x y / 2 := by
  obtain ⟨mid, hmeas, hmem⟩ := OptimizationDynamics.Correspondence.exists_measurable_forall_mem
    (Z := X × X) (X := X) (M := midpointSet)
    isClosed_midpointSet
    (fun p ↦ HasMetricMidpoints.exists_midpoint p.1 p.2)
    isEffrosMeasurable_midpointSet
  exact ⟨mid, hmeas, fun x y ↦ hmem (x, y)⟩

end MeasurableMidpointSelector

section DyadicGeodesicSelector

variable {X : Type*} [MetricSpace X]

omit [MetricSpace X] in
private noncomputable def dyadicMid (mid : X × X → X) (x y : X) :
    (n : ℕ) → Fin (2 ^ n + 1) → X
  | 0, i => if i.1 = 0 then x else y
  | n + 1, i =>
      if hi : i.1 % 2 = 0 then
        dyadicMid mid x y n ⟨i.1 / 2, by omega⟩
      else
        mid (dyadicMid mid x y n ⟨i.1 / 2, by omega⟩,
             dyadicMid mid x y n ⟨i.1 / 2 + 1, by omega⟩)

omit [MetricSpace X] in
private theorem dyadicMid_succ_even (mid : X × X → X) (x y : X) (n k : ℕ)
    (hk : k < 2 ^ (n + 1) + 1) (hev : k % 2 = 0) :
    dyadicMid mid x y (n + 1) ⟨k, hk⟩ =
      dyadicMid mid x y n ⟨k / 2, by omega⟩ := by
  rw [dyadicMid]
  simp [hev]

omit [MetricSpace X] in
private theorem dyadicMid_succ_odd (mid : X × X → X) (x y : X) (n k : ℕ)
    (hk : k < 2 ^ (n + 1) + 1) (hodd : k % 2 ≠ 0) :
    dyadicMid mid x y (n + 1) ⟨k, hk⟩ =
      mid (dyadicMid mid x y n ⟨k / 2, by omega⟩,
        dyadicMid mid x y n ⟨k / 2 + 1, by omega⟩) := by
  rw [dyadicMid]
  simp [hodd]

omit [MetricSpace X] in
private theorem measurable_dyadicMid [MeasurableSpace X] {mid : X × X → X}
    (hmid : Measurable mid) (n : ℕ) (i : Fin (2 ^ n + 1)) :
    Measurable (fun p : X × X ↦ dyadicMid mid p.1 p.2 n i) := by
  induction n with
  | zero =>
    change Measurable (fun p : X × X ↦ if i.1 = 0 then p.1 else p.2)
    split_ifs <;> [exact measurable_fst; exact measurable_snd]
  | succ n ih =>
    by_cases hi : i.1 % 2 = 0
    · have hfn : (fun p : X × X ↦ dyadicMid mid p.1 p.2 (n + 1) i) =
          fun p : X × X ↦ dyadicMid mid p.1 p.2 n ⟨i.1 / 2, by omega⟩ := by
        funext p
        exact dyadicMid_succ_even mid p.1 p.2 n i.1 i.2 hi
      rw [hfn]
      exact ih ⟨i.1 / 2, by omega⟩
    · have hfn : (fun p : X × X ↦ dyadicMid mid p.1 p.2 (n + 1) i) =
          fun p : X × X ↦ mid (dyadicMid mid p.1 p.2 n ⟨i.1 / 2, by omega⟩,
            dyadicMid mid p.1 p.2 n ⟨i.1 / 2 + 1, by omega⟩) := by
        funext p
        exact dyadicMid_succ_odd mid p.1 p.2 n i.1 i.2 hi
      rw [hfn]
      exact hmid.comp ((ih ⟨i.1 / 2, by omega⟩).prodMk (ih ⟨i.1 / 2 + 1, by omega⟩))

omit [MetricSpace X] in
private theorem dyadicMid_zero (mid : X × X → X) (x y : X) (n : ℕ) :
    dyadicMid mid x y n ⟨0, Nat.succ_pos _⟩ = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dyadicMid_succ_even mid x y n 0 (Nat.succ_pos _) rfl]
    simpa [Nat.zero_div] using ih

omit [MetricSpace X] in
private theorem dyadicMid_end (mid : X × X → X) (x y : X) (n : ℕ) :
    dyadicMid mid x y n ⟨2 ^ n, Nat.lt_succ_self _⟩ = y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hev : (2 ^ (n + 1)) % 2 = 0 := by rw [pow_succ]; omega
    rw [dyadicMid_succ_even mid x y n (2 ^ (n + 1)) (Nat.lt_succ_self _) hev]
    have hdiv : dyadicMid mid x y n ⟨(2 ^ (n + 1)) / 2, by rw [pow_succ]; omega⟩ =
        dyadicMid mid x y n ⟨2 ^ n, Nat.lt_succ_self _⟩ :=
      congrArg (dyadicMid mid x y n) (Fin.ext (by
        change (2 ^ (n + 1)) / 2 = 2 ^ n
        rw [pow_succ]
        omega))
    rw [hdiv, ih]

private theorem dyadicMid_adj (mid : X × X → X)
    (hmid : ∀ a b : X, dist a (mid (a, b)) = dist a b / 2 ∧ dist (mid (a, b)) b = dist a b / 2)
    (x y : X) (n k : ℕ) (hk : k < 2 ^ n) :
    dist (dyadicMid mid x y n ⟨k, by omega⟩) (dyadicMid mid x y n ⟨k + 1, by omega⟩) =
      dist x y / (2 : ℝ) ^ n := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [dyadicMid]
  | succ n ih =>
    have hk_bound : k < 2 ^ n * 2 := by simpa [pow_succ] using hk
    have h_ih := ih (k / 2) (by omega)
    by_cases hk2 : k % 2 = 0
    · have hk1_odd : (k + 1) % 2 ≠ 0 := by omega
      rw [dyadicMid_succ_even mid x y n k (by omega) hk2,
        dyadicMid_succ_odd mid x y n (k + 1) (by omega) hk1_odd]
      have h1 : dyadicMid mid x y n ⟨(k + 1) / 2, by omega⟩ =
          dyadicMid mid x y n ⟨k / 2, by omega⟩ :=
        congrArg (dyadicMid mid x y n) (Fin.ext (by dsimp; omega))
      have h2 : dyadicMid mid x y n ⟨(k + 1) / 2 + 1, by omega⟩ =
          dyadicMid mid x y n ⟨k / 2 + 1, by omega⟩ :=
        congrArg (dyadicMid mid x y n) (Fin.ext (by dsimp; omega))
      rw [h1, h2, (hmid _ _).1, h_ih]
      ring
    · have hk1_ev : (k + 1) % 2 = 0 := by omega
      rw [dyadicMid_succ_odd mid x y n k (by omega) hk2,
        dyadicMid_succ_even mid x y n (k + 1) (by omega) hk1_ev]
      have h3 : dyadicMid mid x y n ⟨(k + 1) / 2, by omega⟩ =
          dyadicMid mid x y n ⟨k / 2 + 1, by omega⟩ :=
        congrArg (dyadicMid mid x y n) (Fin.ext (by dsimp; omega))
      rw [h3, (hmid _ _).2, h_ih]
      ring

private theorem dyadicMid_dist_le (mid : X × X → X)
    (hmid : ∀ a b : X, dist a (mid (a, b)) = dist a b / 2 ∧ dist (mid (a, b)) b = dist a b / 2)
    (x y : X) (n i j : ℕ) (hij : i ≤ j) (hj : j ≤ 2 ^ n) :
    dist (dyadicMid mid x y n ⟨i, by omega⟩) (dyadicMid mid x y n ⟨j, by omega⟩) ≤
      ((j - i : ℕ) : ℝ) / (2 : ℝ) ^ n * dist x y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have htri := dist_triangle
      (dyadicMid mid x y n ⟨i, by omega⟩)
      (dyadicMid mid x y n ⟨i + d, by omega⟩)
      (dyadicMid mid x y n ⟨i + d + 1, by omega⟩)
    have h_ih : dist (dyadicMid mid x y n ⟨i, by omega⟩)
        (dyadicMid mid x y n ⟨i + d, by omega⟩) ≤ ((d : ℕ) : ℝ) / (2 : ℝ) ^ n * dist x y := by
      have h0 := ih (by omega) (by omega)
      have hsub2 : i + d - i = d := by omega
      rwa [hsub2] at h0
    have h_adj : dist (dyadicMid mid x y n ⟨i + d, by omega⟩)
        (dyadicMid mid x y n ⟨i + (d + 1), by omega⟩) = dist x y / (2 : ℝ) ^ n := by
      simpa only [Nat.add_assoc] using dyadicMid_adj mid hmid x y n (i + d) (by omega)
    have hsub1 : i + (d + 1) - i = d + 1 := by omega
    rw [hsub1]
    have hle1 : dist (dyadicMid mid x y n ⟨i, by omega⟩)
        (dyadicMid mid x y n ⟨i + (d + 1), by omega⟩) ≤
        dist (dyadicMid mid x y n ⟨i, by omega⟩) (dyadicMid mid x y n ⟨i + d, by omega⟩) +
          dist (dyadicMid mid x y n ⟨i + d, by omega⟩)
            (dyadicMid mid x y n ⟨i + (d + 1), by omega⟩) := by
      simpa only [Nat.add_assoc] using htri
    calc dist (dyadicMid mid x y n ⟨i, by omega⟩)
          (dyadicMid mid x y n ⟨i + (d + 1), by omega⟩)
        ≤ ((d : ℕ) : ℝ) / (2 : ℝ) ^ n * dist x y + dist x y / (2 : ℝ) ^ n :=
          hle1.trans (add_le_add h_ih h_adj.le)
      _ = (((d + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ n * dist x y := by
          push_cast; ring

private theorem dyadicMid_dist_eq (mid : X × X → X)
    (hmid : ∀ a b : X, dist a (mid (a, b)) = dist a b / 2 ∧ dist (mid (a, b)) b = dist a b / 2)
    (x y : X) (n i j : ℕ) (hi : i ≤ 2 ^ n) (hj : j ≤ 2 ^ n) :
    dist (dyadicMid mid x y n ⟨i, by omega⟩) (dyadicMid mid x y n ⟨j, by omega⟩) =
      |(j : ℝ) - (i : ℝ)| / (2 : ℝ) ^ n * dist x y := by
  suffices hle : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 ^ n),
      dist (dyadicMid mid x y n ⟨a, by omega⟩) (dyadicMid mid x y n ⟨b, by omega⟩) =
        ((b : ℝ) - (a : ℝ)) / (2 : ℝ) ^ n * dist x y by
    rcases le_total i j with hij | hji
    · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij))]
      exact hle i j hij hj
    · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hji)), dist_comm]
      have heq := hle j i hji hi
      rw [heq]
      ring
  intro a b hab hb
  have hup := dyadicMid_dist_le mid hmid x y n a b hab hb
  have hup' : dist (dyadicMid mid x y n ⟨a, by omega⟩) (dyadicMid mid x y n ⟨b, by omega⟩) ≤
      ((b : ℝ) - (a : ℝ)) / (2 : ℝ) ^ n * dist x y := by
    rwa [Nat.cast_sub hab] at hup
  have h0a := dyadicMid_dist_le mid hmid x y n 0 a (Nat.zero_le a) (hab.trans hb)
  have hb2 := dyadicMid_dist_le mid hmid x y n b (2 ^ n) hb le_rfl
  rw [Nat.sub_zero] at h0a
  rw [Nat.cast_sub hb] at hb2
  have htot : dist x y ≤
      dist (dyadicMid mid x y n ⟨0, Nat.succ_pos _⟩) (dyadicMid mid x y n ⟨a, by omega⟩) +
      dist (dyadicMid mid x y n ⟨a, by omega⟩) (dyadicMid mid x y n ⟨b, by omega⟩) +
      dist (dyadicMid mid x y n ⟨b, by omega⟩)
        (dyadicMid mid x y n ⟨2 ^ n, Nat.lt_succ_self _⟩) := by
    rw [dyadicMid_zero, dyadicMid_end]
    have h1 := dist_triangle x (dyadicMid mid x y n ⟨a, by omega⟩)
      (dyadicMid mid x y n ⟨b, by omega⟩)
    have h2 := dist_triangle x (dyadicMid mid x y n ⟨b, by omega⟩) y
    linarith
  have hsum :
      dist (dyadicMid mid x y n ⟨0, Nat.succ_pos _⟩) (dyadicMid mid x y n ⟨a, by omega⟩) +
        dist (dyadicMid mid x y n ⟨b, by omega⟩)
          (dyadicMid mid x y n ⟨2 ^ n, Nat.lt_succ_self _⟩) ≤
        ((a : ℝ) / (2 : ℝ) ^ n) * dist x y +
          (((2 ^ n : ℕ) : ℝ) - (b : ℝ)) / (2 : ℝ) ^ n * dist x y :=
    add_le_add h0a hb2
  have hfrac : ((a : ℝ) / (2 : ℝ) ^ n) * dist x y + ((b : ℝ) - (a : ℝ)) / (2 : ℝ) ^ n * dist x y +
      (((2 ^ n : ℕ) : ℝ) - (b : ℝ)) / (2 : ℝ) ^ n * dist x y = dist x y := by
    have h2pos : (2 : ℝ) ^ n ≠ 0 := by positivity
    push_cast
    field_simp [h2pos]
    ring
  linarith

omit [MetricSpace X] in
private theorem dyadicMid_cast (mid : X × X → X) (x y : X) {n m : ℕ} (h : n = m)
    {k : ℕ} (hn : k < 2 ^ n + 1) (hm : k < 2 ^ m + 1) :
    dyadicMid mid x y n ⟨k, hn⟩ = dyadicMid mid x y m ⟨k, hm⟩ := by
  subst h
  rfl

omit [MetricSpace X] in
private theorem dyadicMid_refine (mid : X × X → X) (x y : X) (n i d : ℕ) (hi : i ≤ 2 ^ n) :
    dyadicMid mid x y (n + d)
        ⟨i * 2 ^ d, by rw [pow_add]; nlinarith [Nat.one_le_two_pow (n := d)]⟩ =
      dyadicMid mid x y n ⟨i, by omega⟩ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hmul2 : i * 2 ^ (d + 1) = 2 * (i * 2 ^ d) := by ring
    have hbound1 : i * 2 ^ (d + 1) < 2 ^ (n + (d + 1)) + 1 :=
      Nat.lt_succ_of_le (by rw [pow_add 2 n (d + 1)]; exact Nat.mul_le_mul_right (2 ^ (d + 1)) hi)
    have hbound1' : i * 2 ^ (d + 1) < 2 ^ ((n + d) + 1) + 1 := by
      simpa only [Nat.add_assoc] using hbound1
    have hbound2 : i * 2 ^ d < 2 ^ (n + d) + 1 :=
      Nat.lt_succ_of_le (by rw [pow_add 2 n d]; exact Nat.mul_le_mul_right (2 ^ d) hi)
    have hev : (i * 2 ^ (d + 1)) % 2 = 0 := by omega
    have hlhs : dyadicMid mid x y (n + (d + 1)) ⟨i * 2 ^ (d + 1), hbound1⟩ =
        dyadicMid mid x y ((n + d) + 1) ⟨i * 2 ^ (d + 1), hbound1'⟩ :=
      dyadicMid_cast mid x y (Nat.add_assoc n d 1).symm hbound1 hbound1'
    rw [hlhs, dyadicMid_succ_even mid x y (n + d) (i * 2 ^ (d + 1)) hbound1' hev]
    have hmid_eq : dyadicMid mid x y (n + d) ⟨(i * 2 ^ (d + 1)) / 2, by omega⟩ =
        dyadicMid mid x y (n + d) ⟨i * 2 ^ d, hbound2⟩ :=
      congrArg (dyadicMid mid x y (n + d)) (Fin.ext (by dsimp; omega))
    exact hmid_eq.trans ih

private noncomputable def dyadicIdx (n : ℕ) (t : unitInterval) : ℕ :=
  min (2 ^ n) (Nat.floor ((t : ℝ) * (2 : ℝ) ^ n))

private theorem dyadicIdx_le (n : ℕ) (t : unitInterval) : dyadicIdx n t ≤ 2 ^ n :=
  min_le_left _ _

private theorem dyadicIdx_zero (n : ℕ) : dyadicIdx n 0 = 0 := by
  simp [dyadicIdx]

private theorem dyadicIdx_one (n : ℕ) : dyadicIdx n 1 = 2 ^ n := by
  have hfl : Nat.floor ((2 : ℝ) ^ n) = 2 ^ n := by
    exact_mod_cast Nat.floor_natCast (2 ^ n)
  simp [dyadicIdx, hfl]

private theorem dyadicIdx_approx (n : ℕ) (t : unitInterval) :
    |(dyadicIdx n t : ℝ) / (2 : ℝ) ^ n - (t : ℝ)| ≤ 1 / (2 : ℝ) ^ n := by
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  by_cases hfl : Nat.floor ((t : ℝ) * (2 : ℝ) ^ n) ≤ 2 ^ n
  · have hidx : dyadicIdx n t = Nat.floor ((t : ℝ) * (2 : ℝ) ^ n) := min_eq_right hfl
    rw [hidx]
    have h1 : (Nat.floor ((t : ℝ) * (2 : ℝ) ^ n) : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ n :=
      Nat.floor_le (mul_nonneg ht0 hpow_pos.le)
    have h2 : (t : ℝ) * (2 : ℝ) ^ n < (Nat.floor ((t : ℝ) * (2 : ℝ) ^ n) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add]
      have : (t : ℝ) ≤ ((Nat.floor ((t : ℝ) * (2 : ℝ) ^ n) : ℝ) + 1) / (2 : ℝ) ^ n :=
        (le_div_iff₀ hpow_pos).mpr h2.le
      linarith [show ((Nat.floor ((t : ℝ) * (2 : ℝ) ^ n) : ℝ) + 1) / (2 : ℝ) ^ n =
        (Nat.floor ((t : ℝ) * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n by ring]
    · have : (Nat.floor ((t : ℝ) * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n ≤ (t : ℝ) :=
        (div_le_iff₀ hpow_pos).mpr h1
      linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n by positivity]
  · have hge : 2 ^ n ≤ Nat.floor ((t : ℝ) * (2 : ℝ) ^ n) := Nat.le_of_not_ge hfl
    have hidx : dyadicIdx n t = 2 ^ n := min_eq_left hge
    have hle1 : (t : ℝ) * (2 : ℝ) ^ n ≤ ((2 ^ n : ℕ) : ℝ) := by
      calc (t : ℝ) * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right ht1 hpow_pos.le
        _ = ((2 ^ n : ℕ) : ℝ) := by push_cast; ring
    have hfl_eq : Nat.floor ((t : ℝ) * (2 : ℝ) ^ n) ≤ 2 ^ n := by
      exact Nat.floor_le_of_le (by simpa using hle1)
    omega

/-- From any Borel-measurable midpoint selector on a complete metric space, dyadic iteration and
pointwise limits construct a Borel-measurable constant-speed geodesic selector `γ`. -/
theorem exists_measurable_geodesicSelector_of_midpoint [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] (mid : X × X → X) (hmid_meas : Measurable mid)
    (hmid : ∀ a b : X, dist a (mid (a, b)) = dist a b / 2 ∧ dist (mid (a, b)) b = dist a b / 2) :
    ∃ γ : X × X → unitInterval → X,
      (∀ x y : X, γ (x, y) 0 = x ∧ γ (x, y) 1 = y) ∧
      (∀ x y : X, ∀ s t : unitInterval,
        dist (γ (x, y) s) (γ (x, y) t) = |(t : ℝ) - (s : ℝ)| * dist x y) ∧
      (∀ t : unitInterval, Measurable (fun p : X × X ↦ γ p t)) := by
  rcases isEmpty_or_nonempty X with hX | _
  · exact ⟨fun p ↦ isEmptyElim p.1, fun x ↦ isEmptyElim x,
      fun x ↦ isEmptyElim x, fun _ ↦ measurable_of_empty _⟩
  let approx (n : ℕ) (t : unitInterval) (p : X × X) : X :=
    dyadicMid mid p.1 p.2 n ⟨dyadicIdx n t, Nat.lt_succ_of_le (dyadicIdx_le n t)⟩
  have happrox_cauchy (p : X × X) (t : unitInterval) :
      CauchySeq (fun n ↦ approx n t p) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / (2 * (dist p.1 p.2 + 1)))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hnm : n ≤ m generalizing n m
    · rw [dist_comm]
      exact this n hn m hm (le_of_not_ge hnm)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have href := dyadicMid_refine mid p.1 p.2 n (dyadicIdx n t) d (dyadicIdx_le n t)
    have hdist_eq : dist (approx (n + d) t p) (approx n t p) =
        |((dyadicIdx n t * 2 ^ d : ℕ) : ℝ) - (dyadicIdx (n + d) t : ℝ)| /
          (2 : ℝ) ^ (n + d) * dist p.1 p.2 := by
      dsimp [approx]
      rw [← href, dist_comm, abs_sub_comm]
      exact dyadicMid_dist_eq mid hmid p.1 p.2 (n + d) (dyadicIdx n t * 2 ^ d)
        (dyadicIdx (n + d) t)
        (by rw [pow_add]; exact Nat.mul_le_mul_right _ (dyadicIdx_le n t))
        (dyadicIdx_le (n + d) t)
    have hdiff_le :
        |((dyadicIdx n t * 2 ^ d : ℕ) : ℝ) - (dyadicIdx (n + d) t : ℝ)| / (2 : ℝ) ^ (n + d) ≤
          (1 / (2 : ℝ) ^ n) + (1 / (2 : ℝ) ^ (n + d)) := by
      have heq_frac :
          ((dyadicIdx n t * 2 ^ d : ℕ) : ℝ) - (dyadicIdx (n + d) t : ℝ) =
            (2 : ℝ) ^ (n + d) * ((dyadicIdx n t : ℝ) / (2 : ℝ) ^ n -
              (dyadicIdx (n + d) t : ℝ) / (2 : ℝ) ^ (n + d)) := by
        have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
        have h2d : (2 : ℝ) ^ (n + d) ≠ 0 := by positivity
        push_cast
        rw [pow_add]
        field_simp [h2n]
      rw [heq_frac, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + d)),
        mul_div_cancel_left₀ _ (by positivity)]
      calc |(dyadicIdx n t : ℝ) / (2 : ℝ) ^ n - (dyadicIdx (n + d) t : ℝ) / (2 : ℝ) ^ (n + d)|
          = |((dyadicIdx n t : ℝ) / (2 : ℝ) ^ n - (t : ℝ)) -
              ((dyadicIdx (n + d) t : ℝ) / (2 : ℝ) ^ (n + d) - (t : ℝ))| := by ring_nf
        _ ≤ |(dyadicIdx n t : ℝ) / (2 : ℝ) ^ n - (t : ℝ)| +
              |(dyadicIdx (n + d) t : ℝ) / (2 : ℝ) ^ (n + d) - (t : ℝ)| := abs_sub _ _
        _ ≤ 1 / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ (n + d) :=
            add_le_add (dyadicIdx_approx n t) (dyadicIdx_approx (n + d) t)
    have hpow_le : (1 / (2 : ℝ) ^ n) + (1 / (2 : ℝ) ^ (n + d)) ≤ 2 * (1 / 2 : ℝ) ^ N := by
      have h1 : 1 / (2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N := by
        rw [one_div, one_div, inv_pow]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
      have h2 : 1 / (2 : ℝ) ^ (n + d) ≤ (1 / 2 : ℝ) ^ N := by
        rw [one_div, one_div, inv_pow]
        exact inv_anti₀ (by positivity)
          (pow_le_pow_right₀ (by norm_num) (hn.trans (Nat.le_add_right _ _)))
      linarith
    have hN_mul : 2 * (1 / 2 : ℝ) ^ N * dist p.1 p.2 < ε := by
      have hd_lt : dist p.1 p.2 < dist p.1 p.2 + 1 := by linarith
      have hN' : (1 / 2 : ℝ) ^ N * (2 * (dist p.1 p.2 + 1)) < ε :=
        (lt_div_iff₀ (by positivity : 0 < 2 * (dist p.1 p.2 + 1))).mp hN
      calc 2 * (1 / 2 : ℝ) ^ N * dist p.1 p.2
          ≤ 2 * (1 / 2 : ℝ) ^ N * (dist p.1 p.2 + 1) :=
            mul_le_mul_of_nonneg_left hd_lt.le (by positivity)
        _ = (1 / 2 : ℝ) ^ N * (2 * (dist p.1 p.2 + 1)) := by ring
        _ < ε := hN'
    calc dist (approx (n + d) t p) (approx n t p)
        ≤ (1 / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ (n + d)) * dist p.1 p.2 := by
          rw [hdist_eq]
          exact mul_le_mul_of_nonneg_right hdiff_le dist_nonneg
      _ ≤ (2 * (1 / 2 : ℝ) ^ N) * dist p.1 p.2 :=
          mul_le_mul_of_nonneg_right hpow_le dist_nonneg
      _ < ε := hN_mul
  let γ (p : X × X) (t : unitInterval) : X :=
    limUnder atTop (fun n ↦ approx n t p)
  have hγ_tend (p : X × X) (t : unitInterval) :
      Tendsto (fun n ↦ approx n t p) atTop (𝓝 (γ p t)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (happrox_cauchy p t))
  refine ⟨γ, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · have h0 : (fun n ↦ approx n 0 (x, y)) = fun _ ↦ x := by
        funext n
        dsimp [approx]
        rw [show (⟨dyadicIdx n 0, Nat.lt_succ_of_le (dyadicIdx_le n 0)⟩ : Fin (2 ^ n + 1)) =
            ⟨0, Nat.succ_pos _⟩ from Fin.ext (dyadicIdx_zero n), dyadicMid_zero]
      exact tendsto_nhds_unique (hγ_tend (x, y) 0) (by rw [h0]; exact tendsto_const_nhds)
    · have h1 : (fun n ↦ approx n 1 (x, y)) = fun _ ↦ y := by
        funext n
        dsimp [approx]
        rw [show (⟨dyadicIdx n 1, Nat.lt_succ_of_le (dyadicIdx_le n 1)⟩ : Fin (2 ^ n + 1)) =
            ⟨2 ^ n, Nat.lt_succ_self _⟩ from Fin.ext (dyadicIdx_one n), dyadicMid_end]
      exact tendsto_nhds_unique (hγ_tend (x, y) 1) (by rw [h1]; exact tendsto_const_nhds)
  · intro x y s t
    have hdist_lim :
        Tendsto (fun n ↦ dist (approx n s (x, y)) (approx n t (x, y))) atTop
          (𝓝 (dist (γ (x, y) s) (γ (x, y) t))) :=
      (continuous_fst.dist continuous_snd).continuousAt.tendsto.comp
        ((hγ_tend (x, y) s).prodMk_nhds (hγ_tend (x, y) t))
    have hdist_eq (n : ℕ) :
        dist (approx n s (x, y)) (approx n t (x, y)) =
          |((dyadicIdx n t : ℝ) / (2 : ℝ) ^ n) - ((dyadicIdx n s : ℝ) / (2 : ℝ) ^ n)| *
            dist x y := by
      dsimp [approx]
      have hdiv_eq : |((dyadicIdx n t : ℝ) - (dyadicIdx n s : ℝ))| / (2 : ℝ) ^ n =
          |((dyadicIdx n t : ℝ) / (2 : ℝ) ^ n) - ((dyadicIdx n s : ℝ) / (2 : ℝ) ^ n)| := by
        rw [← sub_div, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
      rw [dyadicMid_dist_eq mid hmid x y n (dyadicIdx n s) (dyadicIdx n t)
        (dyadicIdx_le n s) (dyadicIdx_le n t), hdiv_eq]
    have hfrac_s : Tendsto (fun n ↦ (dyadicIdx n s : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 (s : ℝ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      calc |(dyadicIdx n s : ℝ) / (2 : ℝ) ^ n - (s : ℝ)| ≤ 1 / (2 : ℝ) ^ n :=
            dyadicIdx_approx n s
        _ ≤ (1 / 2 : ℝ) ^ N := by
            rw [one_div, one_div, inv_pow]
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
        _ < ε := hN
    have hfrac_t : Tendsto (fun n ↦ (dyadicIdx n t : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 (t : ℝ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      calc |(dyadicIdx n t : ℝ) / (2 : ℝ) ^ n - (t : ℝ)| ≤ 1 / (2 : ℝ) ^ n :=
            dyadicIdx_approx n t
        _ ≤ (1 / 2 : ℝ) ^ N := by
            rw [one_div, one_div, inv_pow]
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
        _ < ε := hN
    have hrhs_lim :
        Tendsto (fun n ↦ dist (approx n s (x, y)) (approx n t (x, y))) atTop
          (𝓝 (|(t : ℝ) - (s : ℝ)| * dist x y)) := by
      simp_rw [hdist_eq]
      exact ((hfrac_t.sub hfrac_s).abs).mul_const (dist x y)
    exact tendsto_nhds_unique hdist_lim hrhs_lim
  · intro t
    exact measurable_of_tendsto_metrizable
      (fun n ↦ measurable_dyadicMid hmid_meas n
        ⟨dyadicIdx n t, Nat.lt_succ_of_le (dyadicIdx_le n t)⟩)
      (tendsto_pi_nhds.mpr fun p ↦ hγ_tend p t)

/-- On any proper metric midpoint space, there exists a Borel-measurable constant-speed
geodesic selector `γ : X × X → unitInterval → X`. -/
theorem exists_measurable_geodesicSelector_of_proper
    [ProperSpace X] [MeasurableSpace X] [BorelSpace X] [HasMetricMidpoints X] :
    ∃ γ : X × X → unitInterval → X,
      (∀ x y : X, γ (x, y) 0 = x ∧ γ (x, y) 1 = y) ∧
      (∀ x y : X, ∀ s t : unitInterval,
        dist (γ (x, y) s) (γ (x, y) t) = |(t : ℝ) - (s : ℝ)| * dist x y) ∧
      (∀ t : unitInterval, Measurable (fun p : X × X ↦ γ p t)) := by
  obtain ⟨mid, hmid_meas, hmid⟩ := exists_measurable_midpoint_of_proper (X := X)
  exact exists_measurable_geodesicSelector_of_midpoint mid hmid_meas hmid

end DyadicGeodesicSelector

section WassersteinGeodesics

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [SecondCountableTopology X] [StandardBorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X] in
private theorem dist_geodesic_le_add {γ : X × X → unitInterval → X}
    (hγ0 : ∀ x y : X, γ (x, y) 0 = x)
    (hγ_speed : ∀ x y : X, ∀ s t : unitInterval,
      dist (γ (x, y) s) (γ (x, y) t) = |(t : ℝ) - (s : ℝ)| * dist x y)
    (x y o : X) (t : unitInterval) :
    dist (γ (x, y) t) o ≤ dist x y + dist x o := by
  have h1 : dist (γ (x, y) t) x ≤ dist x y := by
    have h0t : dist (γ (x, y) t) x = dist (γ (x, y) 0) (γ (x, y) t) := by rw [hγ0 x y, dist_comm]
    rw [h0t, hγ_speed x y 0 t, Set.Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1]
    exact mul_le_of_le_one_left dist_nonneg t.2.2
  linarith [dist_triangle (γ (x, y) t) x o]

/-- **General Wasserstein-`p` geodesics (`23.08`, `[villani2009]`, Theorem 7.21 / Corollary 7.22).**
On any second-countable standard Borel metric space equipped with a measurable constant-speed
geodesic selector `γ`, any two `μ, ν : WassersteinPProbability p o` (`1 ≤ p < ∞`) are joined by
a constant-speed `W_p` geodesic `path : unitInterval → WassersteinPProbability p o`.
This differs from `[villani2009]` by working directly on arbitrary Borel metric spaces with a
measurable geodesic selector rather than assuming properness or Polish completeness. -/
@[main_result, cite villani2009
  "Theorem 7.21 (Wasserstein geodesics via geodesic selection)" (relation := adapted)]
theorem exists_wassersteinP_geodesic_of_selector [CompleteSpace X] {p : ℝ} {o : X}
    [hp : Fact (1 ≤ p)]
    (γ : X × X → unitInterval → X)
    (hγ0 : ∀ x y : X, γ (x, y) 0 = x)
    (hγ1 : ∀ x y : X, γ (x, y) 1 = y)
    (hγ_speed : ∀ x y : X, ∀ s t : unitInterval,
      dist (γ (x, y) s) (γ (x, y) t) = |(t : ℝ) - (s : ℝ)| * dist x y)
    (hγ_meas : ∀ t : unitInterval, Measurable (fun z : X × X ↦ γ z t))
    (μ ν : WassersteinPProbability p o) :
    ∃ path : unitInterval → WassersteinPProbability p o,
      path 0 = μ ∧ path 1 = ν ∧
      ∀ s t : unitInterval, dist (path s) (path t) = |(t : ℝ) - (s : ℝ)| * dist μ ν := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  obtain ⟨π, hπc, hπopt⟩ := WassersteinPProbability.exists_optimal_wassersteinPCoupling p
    (μ.toProbabilityMeasure : Measure X) (ν.toProbabilityMeasure : Measure X)
  let : IsProbabilityMeasure π := hπc.isProbabilityMeasure
  let pushMeasure (t : unitInterval) : ProbabilityMeasure X :=
    ⟨π.map (fun z : X × X ↦ γ z t),
      (Measure.isProbabilityMeasure_map_iff (hγ_meas t).aemeasurable).mpr inferInstance⟩
  have hmom (t : unitInterval) : ∫⁻ x : X, edist x o ^ p ∂(pushMeasure t : Measure X) < ⊤ := by
    rw [show (pushMeasure t : Measure X) = π.map (fun z : X × X ↦ γ z t) from rfl,
      lintegral_map (by fun_prop) (hγ_meas t)]
    have hpt (z : X × X) :
        edist (γ z t) o ^ p ≤ (2 : ℝ≥0∞) ^ p * (edist z.1 z.2 ^ p + edist z.1 o ^ p) := by
      have htri : edist (γ z t) o ≤ edist z.1 z.2 + edist z.1 o := by
        rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
        exact ENNReal.ofReal_le_ofReal (dist_geodesic_le_add hγ0 hγ_speed z.1 z.2 o t)
      calc edist (γ z t) o ^ p ≤ (edist z.1 z.2 + edist z.1 o) ^ p :=
            ENNReal.rpow_le_rpow htri hp0.le
        _ ≤ (2 : ℝ≥0∞) ^ p * (edist z.1 z.2 ^ p + edist z.1 o ^ p) := by
            have h2max : edist z.1 z.2 + edist z.1 o ≤ 2 * max (edist z.1 z.2) (edist z.1 o) := by
              rw [two_mul]
              exact add_le_add (le_max_left _ _) (le_max_right _ _)
            calc (edist z.1 z.2 + edist z.1 o) ^ p
                ≤ (2 * max (edist z.1 z.2) (edist z.1 o)) ^ p :=
                  ENNReal.rpow_le_rpow h2max hp0.le
              _ = (2 : ℝ≥0∞) ^ p * max (edist z.1 z.2) (edist z.1 o) ^ p :=
                  ENNReal.mul_rpow_of_nonneg _ _ hp0.le
              _ ≤ (2 : ℝ≥0∞) ^ p * (edist z.1 z.2 ^ p + edist z.1 o ^ p) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  rcases le_total (edist z.1 z.2) (edist z.1 o) with h | h
                  · rw [max_eq_right h]; exact le_add_self
                  · rw [max_eq_left h]; exact le_self_add
    have hcost_fin : ∫⁻ z : X × X, edist z.1 z.2 ^ p ∂π < ⊤ := by
      rw [hπopt]
      have hfin :=
        WassersteinPProbability.wassersteinPCost_lt_top hp0.le μ.finiteMoment ν.finiteMoment
      exact hfin
    have hmom_fin : ∫⁻ z : X × X, edist z.1 o ^ p ∂π < ⊤ := by
      have hmap : ∫⁻ z : X × X, edist z.1 o ^ p ∂π =
          ∫⁻ x : X, edist x o ^ p ∂(μ.toProbabilityMeasure : Measure X) := by
        rw [← hπc.map_fst, lintegral_map (by fun_prop) measurable_fst]
      rw [hmap]
      exact μ.finiteMoment
    calc ∫⁻ z : X × X, edist (γ z t) o ^ p ∂π
        ≤ ∫⁻ z : X × X, (2 : ℝ≥0∞) ^ p * (edist z.1 z.2 ^ p + edist z.1 o ^ p) ∂π :=
          lintegral_mono hpt
      _ = (2 : ℝ≥0∞) ^ p * ((∫⁻ z : X × X, edist z.1 z.2 ^ p ∂π) +
            (∫⁻ z : X × X, edist z.1 o ^ p ∂π)) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.coe_ne_top)
          (ENNReal.add_lt_top.mpr ⟨hcost_fin, hmom_fin⟩)
  let path (t : unitInterval) : WassersteinPProbability p o := ⟨pushMeasure t, hmom t⟩
  have hpath0 : path 0 = μ := by
    apply WassersteinPProbability.ext
    apply Subtype.ext
    change π.map (fun z : X × X ↦ γ z 0) = (μ.toProbabilityMeasure : Measure X)
    have heq : (fun z : X × X ↦ γ z 0) = Prod.fst := funext fun z ↦ hγ0 z.1 z.2
    rw [heq, hπc.map_fst]
  have hpath1 : path 1 = ν := by
    apply WassersteinPProbability.ext
    apply Subtype.ext
    change π.map (fun z : X × X ↦ γ z 1) = (ν.toProbabilityMeasure : Measure X)
    have heq : (fun z : X × X ↦ γ z 1) = Prod.snd := funext fun z ↦ hγ1 z.1 z.2
    rw [heq, hπc.map_snd]
  have hdist_le (s t : unitInterval) :
      dist (path s) (path t) ≤ |(t : ℝ) - (s : ℝ)| * dist μ ν := by
    let πst : Measure (X × X) := π.map (fun z : X × X ↦ (γ z s, γ z t))
    have hst_coup : IsCoupling πst
        ((path s).toProbabilityMeasure : Measure X)
        ((path t).toProbabilityMeasure : Measure X) := by
      let : IsProbabilityMeasure πst :=
        (Measure.isProbabilityMeasure_map_iff
          ((hγ_meas s).prodMk (hγ_meas t)).aemeasurable).mpr inferInstance
      refine ⟨?_, ?_⟩
      · change (π.map (fun z : X × X ↦ (γ z s, γ z t))).map Prod.fst =
            π.map (fun z : X × X ↦ γ z s)
        rw [Measure.map_map measurable_fst ((hγ_meas s).prodMk (hγ_meas t))]
        rfl
      · change (π.map (fun z : X × X ↦ (γ z s, γ z t))).map Prod.snd =
            π.map (fun z : X × X ↦ γ z t)
        rw [Measure.map_map measurable_snd ((hγ_meas s).prodMk (hγ_meas t))]
        rfl
    have hedist_le : edist (path s) (path t) ≤ ENNReal.ofReal |(t : ℝ) - (s : ℝ)| * edist μ ν := by
      rw [WassersteinPProbability.edist_eq,
        show edist μ ν = wassersteinPEDist p (μ.toProbabilityMeasure : Measure X)
          (ν.toProbabilityMeasure : Measure X) from WassersteinPProbability.edist_eq μ ν]
      have hle_int := wassersteinPEDist_le_lintegral_rpow hp0 hst_coup
      have hmap_cost : ∫⁻ w : X × X, edist w.1 w.2 ^ p ∂πst =
          ENNReal.ofReal (|(t : ℝ) - (s : ℝ)| ^ p) * ∫⁻ z : X × X, edist z.1 z.2 ^ p ∂π := by
        dsimp [πst]
        rw [lintegral_map (by fun_prop) ((hγ_meas s).prodMk (hγ_meas t))]
        have hfn : (fun z : X × X ↦ edist (γ z s) (γ z t) ^ p) =
            fun z : X × X ↦ ENNReal.ofReal (|(t : ℝ) - (s : ℝ)| ^ p) * edist z.1 z.2 ^ p := by
          funext z
          rw [edist_dist, hγ_speed z.1 z.2 s t,
            ENNReal.ofReal_mul (abs_nonneg _), ← edist_dist,
            ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
        rw [hfn, lintegral_const_mul _ (by fun_prop)]
      refine hle_int.trans ?_
      rw [hmap_cost, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
          (one_div_nonneg.mpr hp0.le),
        ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
        hπopt]
      rfl
    have h_toReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top μ ν)) hedist_le
    rw [← dist_edist, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      ← dist_edist] at h_toReal
    exact h_toReal
  refine ⟨path, hpath0, hpath1, fun s t ↦ ?_⟩
  apply le_antisymm (hdist_le s t)
  wlog hst : (s : ℝ) ≤ (t : ℝ) generalizing s t
  · rw [dist_comm (path s) (path t), abs_sub_comm]
    exact this t s (le_of_not_ge hst)
  have h0s : dist μ (path s) ≤ (s : ℝ) * dist μ ν := by
    have h0_coe : ((0 : unitInterval) : ℝ) = 0 := rfl
    simpa only [hpath0, h0_coe, sub_zero, abs_of_nonneg s.2.1] using hdist_le 0 s
  have ht1 : dist (path t) ν ≤ (1 - (t : ℝ)) * dist μ ν := by
    have h1_coe : ((1 : unitInterval) : ℝ) = 1 := rfl
    have h1t : (0 : ℝ) ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    simpa only [hpath1, h1_coe, abs_of_nonneg h1t] using hdist_le t 1
  have habs : |(t : ℝ) - (s : ℝ)| = (t : ℝ) - (s : ℝ) := abs_of_nonneg (sub_nonneg.mpr hst)
  rw [habs]
  linarith [dist_triangle μ (path s) ν, dist_triangle (path s) (path t) ν, h0s, ht1]

/-- On any proper metric midpoint space, every pair in `WassersteinPProbability p o` (`1 ≤ p < ∞`)
is joined by a constant-speed `W_p` geodesic. -/
theorem exists_wassersteinP_geodesic_of_proper [ProperSpace X] {p : ℝ} {o : X} [Fact (1 ≤ p)]
    [HasMetricMidpoints X] (μ ν : WassersteinPProbability p o) :
    ∃ path : unitInterval → WassersteinPProbability p o,
      path 0 = μ ∧ path 1 = ν ∧
      ∀ s t : unitInterval, dist (path s) (path t) = |(t : ℝ) - (s : ℝ)| * dist μ ν := by
  obtain ⟨γ, hγ01, hγ_speed, hγ_meas⟩ := exists_measurable_geodesicSelector_of_proper (X := X)
  exact exists_wassersteinP_geodesic_of_selector γ (fun x y ↦ (hγ01 x y).1)
    (fun x y ↦ (hγ01 x y).2) hγ_speed hγ_meas μ ν

/-- On any separable standard Borel normed space (including infinite-dimensional Banach spaces),
linear interpolation provides a continuous geodesic selector, yielding constant-speed `W_p`
geodesics for every `1 ≤ p < ∞`. -/
theorem exists_wassersteinP_geodesic_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [StandardBorelSpace E]
    {p : ℝ} {o : E} [Fact (1 ≤ p)] (μ ν : WassersteinPProbability p o) :
    ∃ path : unitInterval → WassersteinPProbability p o,
      path 0 = μ ∧ path 1 = ν ∧
      ∀ s t : unitInterval, dist (path s) (path t) = |(t : ℝ) - (s : ℝ)| * dist μ ν := by
  let γ (z : E × E) (t : unitInterval) : E := (1 - (t : ℝ)) • z.1 + (t : ℝ) • z.2
  have hγ0 (x y : E) : γ (x, y) 0 = x := by simp [γ]
  have hγ1 (x y : E) : γ (x, y) 1 = y := by simp [γ]
  have hγ_speed (x y : E) (s t : unitInterval) :
      dist (γ (x, y) s) (γ (x, y) t) = |(t : ℝ) - (s : ℝ)| * dist x y := by
    dsimp [γ]
    rw [dist_eq_norm]
    have hdiff : ((1 - (s : ℝ)) • x + (s : ℝ) • y) - ((1 - (t : ℝ)) • x + (t : ℝ) • y) =
        ((t : ℝ) - (s : ℝ)) • (x - y) := by
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
  have hγ_meas (t : unitInterval) : Measurable (fun z : E × E ↦ γ z t) := by
    have hcont : Continuous (fun z : E × E ↦ (1 - (t : ℝ)) • z.1 + (t : ℝ) • z.2) :=
      (continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd)
    exact hcont.measurable
  exact exists_wassersteinP_geodesic_of_selector γ hγ0 hγ1 hγ_speed hγ_meas μ ν

end WassersteinGeodesics

end ProbabilityTheory
