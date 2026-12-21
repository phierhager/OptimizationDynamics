/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Independence.Integration
import OptimizationDynamics.Meta.Provenance

/-!
# Robust gradient estimation via geometric median and median-of-means (`8.11`)

Formalizes geometric-median aggregation and median-of-means (MoM) concentration on arbitrary
real Hilbert spaces `E` (including infinite-dimensional spaces) and general probability spaces
`(Ω, μ)` ([minsker2015], [lugosi2019]):

- `geomMedianObj` and `IsGeomMedian` on any real normed space.
- `geomMedian_majority_ball_bound_normed`: deterministic majority-ball robustness in any real
  normed space (`‖m - c‖ ≤ (2 |G| / (2 |G| - K)) r`).
- `geom_median_majority_ball_bound_hilbert`: sharp Minsker (2015, Lemma 2.1) majority-ball
  robustness in any real Hilbert space (`‖m - c‖ ≤ ((1 - α) / √(1 - 2 α)) r`), proved via
  elementary right-directional derivative analysis handling `m = z_j` directly.
- `geomMedian_exists_of_hilbert`: existence of a geometric median in ANY real Hilbert space
  (no `FiniteDimensional` hypothesis) via orthogonal projection onto `span (range z)`.
- `geomMedian_unique_of_noncollinear`: uniqueness of the geometric median whenever the points
  do not lie on a single affine line.
- `indep_bad_blocks_chernoff_le`: self-contained multiplicative Chernoff bound for independent
  bad-block indicators.
- `mom_geom_median_subgaussian_bound`: Hilbert-space MoM-GM sub-Gaussian concentration under only
  finite block variance `E[‖Z_j - c‖²] ≤ σ_B²`.
- `mom_geom_median_heavy_tailed_bound`: heavy-tailed `p ∈ (1, 2]` MoM-GM sub-Gaussian tail bound
  requiring only `E[‖Z_j - c‖^p] ≤ v_B` (allowing infinite variance when `p < 2`).
- `mom_scalar_subgaussian_bound`: 1D scalar median-of-means sub-Gaussian tail bound
  ([lugosi2019]).
-/

public section

open Finset MeasureTheory ProbabilityTheory Set Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.StochasticOptimization

section GeomMedianCore

variable {E : Type*} [NormedAddCommGroup E]

/-- Sum-of-distances objective defining the geometric (Fermat–Weber / spatial) median of
`z : Fin K → E`. -/
def geomMedianObj {K : ℕ} (z : Fin K → E) (x : E) : ℝ :=
  ∑ j : Fin K, ‖x - z j‖

/-- `m` is a geometric median of `z : Fin K → E` if it globally minimizes `geomMedianObj z`. -/
def IsGeomMedian {K : ℕ} (z : Fin K → E) (m : E) : Prop :=
  ∀ x : E, geomMedianObj z m ≤ geomMedianObj z x

/-- **Majority-ball robustness in any real normed space.**
If strictly more than half of the points `z : Fin K → E` lie in `closedBall c r`, then any
geometric median `m` satisfies `‖m - c‖ ≤ (2 |G| / (2 |G| - K)) * r`. -/
@[folklore, nolint taxonomy]
theorem geomMedian_majority_ball_bound_normed {K : ℕ} {z : Fin K → E} {c m : E} {r : ℝ}
    (hm : IsGeomMedian z m)
    (hmaj : K < 2 * (univ.filter fun j : Fin K ↦ ‖z j - c‖ ≤ r).card) :
    let k : ℝ := (univ.filter fun j : Fin K ↦ ‖z j - c‖ ≤ r).card
    ‖m - c‖ ≤ (2 * k / (2 * k - (K : ℝ))) * r := by
  let G := univ.filter fun j : Fin K ↦ ‖z j - c‖ ≤ r
  have hden : 0 < 2 * (G.card : ℝ) - (K : ℝ) := by
    have : (K : ℝ) < 2 * (G.card : ℝ) := by exact_mod_cast hmaj
    linarith
  have hsum_le : ∑ j : Fin K, (‖m - z j‖ - ‖c - z j‖) ≤ 0 := by
    rw [sum_sub_distrib]
    exact sub_nonpos.mpr (hm c)
  have hsplit : ∑ j : Fin K, (‖m - z j‖ - ‖c - z j‖) =
      ∑ j ∈ G, (‖m - z j‖ - ‖c - z j‖) + ∑ j ∈ Gᶜ, (‖m - z j‖ - ‖c - z j‖) :=
    (sum_add_sum_compl G _).symm
  have hgood : (G.card : ℝ) * (‖m - c‖ - 2 * r) ≤ ∑ j ∈ G, (‖m - z j‖ - ‖c - z j‖) := by
    calc (G.card : ℝ) * (‖m - c‖ - 2 * r)
        = ∑ _j ∈ G, (‖m - c‖ - 2 * r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ G, (‖m - z j‖ - ‖c - z j‖) := sum_le_sum fun j hj ↦ by
          have hjr : ‖z j - c‖ ≤ r := (mem_filter.mp hj).2
          have hcz : ‖c - z j‖ ≤ r := by rwa [norm_sub_rev]
          have htri : ‖m - c‖ ≤ ‖m - z j‖ + ‖z j - c‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (m - z j) (z j - c)
          linarith
  have hbad : -((Gᶜ.card : ℝ) * ‖m - c‖) ≤ ∑ j ∈ Gᶜ, (‖m - z j‖ - ‖c - z j‖) := by
    calc -((Gᶜ.card : ℝ) * ‖m - c‖)
        = ∑ _j ∈ Gᶜ, (-‖m - c‖) := by simp
      _ ≤ ∑ j ∈ Gᶜ, (‖m - z j‖ - ‖c - z j‖) := sum_le_sum fun j _ ↦ by
          have htri : ‖c - z j‖ ≤ ‖c - m‖ + ‖m - z j‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (c - m) (m - z j)
          rw [norm_sub_rev c m] at htri
          linarith
  have hcard : (G.card : ℝ) + (Gᶜ.card : ℝ) = (K : ℝ) := by
    exact_mod_cast (G.card_add_card_compl.trans (by simp))
  have hGsum : (G.card : ℝ) * (‖m - c‖ - 2 * r) - (Gᶜ.card : ℝ) * ‖m - c‖ ≤ 0 := by
    linarith [hsum_le, hsplit, hgood, hbad]
  have hineq : (2 * (G.card : ℝ) - (K : ℝ)) * ‖m - c‖ ≤ 2 * (G.card : ℝ) * r := by
    have hcoeff : (G.card : ℝ) - (Gᶜ.card : ℝ) = 2 * (G.card : ℝ) - (K : ℝ) := by linarith
    calc (2 * (G.card : ℝ) - (K : ℝ)) * ‖m - c‖
        = ((G.card : ℝ) - (Gᶜ.card : ℝ)) * ‖m - c‖ := by rw [hcoeff]
      _ = (G.card : ℝ) * (‖m - c‖ - 2 * r) - (Gᶜ.card : ℝ) * ‖m - c‖ +
            2 * (G.card : ℝ) * r := by ring
      _ ≤ 2 * (G.card : ℝ) * r := by linarith
  change ‖m - c‖ ≤ (2 * (G.card : ℝ) / (2 * (G.card : ℝ) - (K : ℝ))) * r
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  nlinarith [hineq]

end GeomMedianCore

section GeomMedianHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Sharp majority-ball robustness of the geometric median in a Hilbert space (`8.11`,
`[minsker2015]`).**
On any real Hilbert space `E` (possibly infinite-dimensional), if at least `(1 - α) * K` of the
points `z : Fin K → E` lie in `closedBall c r` with `0 ≤ α < 1/2` and `0 < K`, then any geometric
median `m` satisfies `‖m - c‖ ≤ ((1 - α) / √(1 - 2 α)) * r`.

This differs from `[minsker2015]` by working for arbitrary finite point clouds on any real Hilbert
space via an elementary right-directional derivative proof that directly covers `m = z_j`. -/
@[main_result, nolint taxonomy,
  cite minsker2015 "Lemma 2.1 (Geometric median majority-ball bound)" (relation := adapted)]
theorem geom_median_majority_ball_bound_hilbert {K : ℕ} {z : Fin K → E} {c m : E} {r α : ℝ}
    (hK : 0 < K) (hr : 0 ≤ r) (_hα0 : 0 ≤ α) (hα1 : α < 1 / 2)
    (hm : IsGeomMedian z m)
    (hmaj : (1 - α) * (K : ℝ) ≤ ((univ.filter fun j : Fin K ↦ ‖z j - c‖ ≤ r).card : ℝ)) :
    ‖m - c‖ ≤ ((1 - α) / Real.sqrt (1 - 2 * α)) * r := by
  let R : ℝ := ‖m - c‖
  have h12 : 0 < 1 - 2 * α := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - 2 * α) := Real.sqrt_pos.mpr h12
  have hC_ge_one : 1 ≤ (1 - α) / Real.sqrt (1 - 2 * α) := by
    rw [one_le_div hsqrt_pos]
    calc Real.sqrt (1 - 2 * α)
        ≤ Real.sqrt ((1 - α) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg α])
      _ = 1 - α := Real.sqrt_sq (by linarith)
  by_cases hR : R ≤ r
  · exact hR.trans (by nlinarith)
  · have hRgt : r < R := not_le.mp hR
    have hRpos : 0 < R := lt_of_le_of_lt hr hRgt
    let u : E := R⁻¹ • (m - c)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
      exact inv_mul_cancel₀ hRpos.ne'
    let G := univ.filter fun j : Fin K ↦ ‖z j - c‖ ≤ r
    have hcard : (G.card : ℝ) + (Gᶜ.card : ℝ) = (K : ℝ) := by
      exact_mod_cast (G.card_add_card_compl.trans (by simp))
    have hGc_le : (Gᶜ.card : ℝ) ≤ α * (K : ℝ) := by linarith
    have hgood_lim : ∀ j ∈ G,
        Tendsto (fun t : ℝ ↦ (‖(m - z j) - t • u‖ - ‖m - z j‖) / t)
          (𝓝[>] 0) (𝓝 (-⟪m - z j, u⟫_ℝ / ‖m - z j‖)) := by
      intro j hj
      have hjr : ‖z j - c‖ ≤ r := (mem_filter.mp hj).2
      have hne : m - z j ≠ 0 := by
        intro h0
        have heq : m = z j := sub_eq_zero.mp h0
        have hlt : ‖z j - c‖ < R := lt_of_le_of_lt hjr hRgt
        rw [← heq] at hlt
        exact lt_irrefl R hlt
      have hnorm_pos : 0 < ‖m - z j‖ := norm_pos_iff.mpr hne
      have hsq_deriv : HasDerivAt (fun t : ℝ ↦ ‖(m - z j) - t • u‖ ^ 2)
          (-2 * ⟪m - z j, u⟫_ℝ) 0 := by
        have hrew : (fun t : ℝ ↦ ‖(m - z j) - t • u‖ ^ 2) =
            fun t : ℝ ↦ ‖m - z j‖ ^ 2 - 2 * ⟪m - z j, u⟫_ℝ * t + t ^ 2 := by
          ext t
          rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hu_norm,
            mul_one, sq_abs]
          ring
        rw [hrew]
        have hd1 : HasDerivAt (fun t : ℝ ↦ ‖m - z j‖ ^ 2 - 2 * ⟪m - z j, u⟫_ℝ * t)
            (0 - 2 * ⟪m - z j, u⟫_ℝ * 1) 0 :=
          (hasDerivAt_const 0 _).sub ((hasDerivAt_id 0).const_mul _)
        have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
          hasDerivAt_pow 2 (0 : ℝ)
        have hadd := hd1.add hd2
        refine hadd.congr_deriv (by norm_num)
      have hsqrt_d : HasDerivAt (fun t : ℝ ↦ Real.sqrt (‖(m - z j) - t • u‖ ^ 2))
          ((-2 * ⟪m - z j, u⟫_ℝ) / (2 * Real.sqrt (‖(m - z j) - (0 : ℝ) • u‖ ^ 2))) 0 :=
        ((Real.hasDerivAt_sqrt (by simpa using (sq_pos_of_pos hnorm_pos).ne')).comp 0 hsq_deriv)
          |>.congr_deriv (by ring)
      have heq_fn : (fun t : ℝ ↦ Real.sqrt (‖(m - z j) - t • u‖ ^ 2)) =
          fun t : ℝ ↦ ‖(m - z j) - t • u‖ := by
        ext t; exact Real.sqrt_sq (norm_nonneg _)
      have heq_val : (-2 * ⟪m - z j, u⟫_ℝ) /
          (2 * Real.sqrt (‖(m - z j) - (0 : ℝ) • u‖ ^ 2)) =
          -⟪m - z j, u⟫_ℝ / ‖m - z j‖ := by
        rw [zero_smul, sub_zero, Real.sqrt_sq (norm_nonneg _)]; ring
      rw [heq_fn, heq_val] at hsqrt_d
      simpa [sub_zero, smul_eq_mul, div_eq_inv_mul] using
        hsqrt_d.tendsto_slope_zero_right
    have hgood_cos : ∀ j ∈ G,
        Real.sqrt (R ^ 2 - r ^ 2) / R ≤ ⟪m - z j, u⟫_ℝ / ‖m - z j‖ := by
      intro j hj
      have hjr : ‖z j - c‖ ≤ r := (mem_filter.mp hj).2
      have hne : m - z j ≠ 0 := by
        intro h0
        have heq : m = z j := sub_eq_zero.mp h0
        have hlt : ‖z j - c‖ < R := lt_of_le_of_lt hjr hRgt
        rw [← heq] at hlt
        exact lt_irrefl R hlt
      have hnorm_pos : 0 < ‖m - z j‖ := norm_pos_iff.mpr hne
      let a : ℝ := ⟪z j - c, u⟫_ℝ
      have hmu : ⟪m - c, u⟫_ℝ = R := by
        dsimp [u]; rw [inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hRpos.ne']; ring
      have hnum : ⟪m - z j, u⟫_ℝ = R - a := by
        have : m - z j = (m - c) - (z j - c) := by abel
        rw [this, inner_sub_left, hmu]
      have hb_sq : ‖m - z j‖ ^ 2 = (R - a) ^ 2 + (‖z j - c‖ ^ 2 - a ^ 2) := by
        have hrew : m - z j = (m - c) - (z j - c) := by abel
        rw [hrew, norm_sub_sq_real]
        have hmc : ⟪m - c, z j - c⟫_ℝ = R * a := by
          dsimp [a, u]
          rw [real_inner_comm (z j - c), inner_smul_right]
          field_simp [hRpos.ne']
        have hmcn : ‖m - c‖ ^ 2 = R ^ 2 := rfl
        linarith
      have hR2r2 : 0 ≤ R ^ 2 - r ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hr hRgt.le 2)
      have ha_le : a ≤ r := by
        have : |a| ≤ ‖z j - c‖ := by simpa [hu_norm] using abs_real_inner_le_norm (z j - c) u
        exact (le_abs_self a).trans (this.trans hjr)
      have hnum_pos : 0 ≤ ⟪m - z j, u⟫_ℝ := by linarith
      have hsq_ineq : (R ^ 2 - r ^ 2) * ‖m - z j‖ ^ 2 ≤ R ^ 2 * ⟪m - z j, u⟫_ℝ ^ 2 := by
        rw [hb_sq, hnum]
        have hzr : ‖z j - c‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hjr 2
        nlinarith [sq_nonneg (R * a - r ^ 2), hR2r2]
      rw [div_le_div_iff₀ hRpos hnorm_pos]
      have hsq_rhs : (Real.sqrt (R ^ 2 - r ^ 2) * ‖m - z j‖) ^ 2 ≤
          (⟪m - z j, u⟫_ℝ * R) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hR2r2, mul_pow]; linarith
      have hnn1 : 0 ≤ Real.sqrt (R ^ 2 - r ^ 2) * ‖m - z j‖ := by positivity
      have hnn2 : 0 ≤ ⟪m - z j, u⟫_ℝ * R := by positivity
      nlinarith [hsq_rhs, hnn1, hnn2]
    have hsum_ineq : 0 ≤ ∑ j ∈ G, (-⟪m - z j, u⟫_ℝ / ‖m - z j‖) + (Gᶜ.card : ℝ) := by
      have hlow : ∀ t : ℝ, 0 < t →
          0 ≤ ∑ j ∈ G, ((‖(m - z j) - t • u‖ - ‖m - z j‖) / t) + (Gᶜ.card : ℝ) := by
        intro t ht
        have hopt := sub_nonneg.mpr (hm (m - t • u))
        have hdiv : 0 ≤ (geomMedianObj z (m - t • u) - geomMedianObj z m) / t :=
          div_nonneg hopt ht.le
        have hrew : (geomMedianObj z (m - t • u) - geomMedianObj z m) / t =
            ∑ j : Fin K, ((‖(m - z j) - t • u‖ - ‖m - z j‖) / t) := by
          dsimp [geomMedianObj]
          rw [← sum_sub_distrib, sum_div]
          refine sum_congr rfl fun j _ ↦ ?_
          have : m - t • u - z j = (m - z j) - t • u := by abel
          rw [this]
        rw [hrew, ← sum_add_sum_compl G] at hdiv
        have hbad_le : ∑ j ∈ Gᶜ, ((‖(m - z j) - t • u‖ - ‖m - z j‖) / t) ≤ (Gᶜ.card : ℝ) := by
          calc ∑ j ∈ Gᶜ, ((‖(m - z j) - t • u‖ - ‖m - z j‖) / t)
              ≤ ∑ _j ∈ Gᶜ, (1 : ℝ) := sum_le_sum fun j _ ↦ by
                rw [div_le_one ht]
                have htri := norm_sub_le (m - z j) (t • u)
                rw [norm_smul, Real.norm_of_nonneg ht.le, hu_norm, mul_one] at htri
                linarith
            _ = (Gᶜ.card : ℝ) := by simp
        linarith
      have htend : Tendsto (fun t : ℝ ↦
          ∑ j ∈ G, ((‖(m - z j) - t • u‖ - ‖m - z j‖) / t) + (Gᶜ.card : ℝ))
          (𝓝[>] 0) (𝓝 (∑ j ∈ G, (-⟪m - z j, u⟫_ℝ / ‖m - z j‖) + (Gᶜ.card : ℝ))) :=
        (tendsto_finsetSum G hgood_lim).add tendsto_const_nhds
      exact ge_of_tendsto htend (eventually_of_mem self_mem_nhdsWithin hlow)
    have hsum_good_le : ∑ j ∈ G, (-⟪m - z j, u⟫_ℝ / ‖m - z j‖) ≤
        -((G.card : ℝ) * (Real.sqrt (R ^ 2 - r ^ 2) / R)) := by
      calc ∑ j ∈ G, (-⟪m - z j, u⟫_ℝ / ‖m - z j‖)
          ≤ ∑ _j ∈ G, (-(Real.sqrt (R ^ 2 - r ^ 2) / R)) := sum_le_sum fun j hj ↦ by
            have := hgood_cos j hj
            rw [neg_div]; linarith
        _ = -((G.card : ℝ) * (Real.sqrt (R ^ 2 - r ^ 2) / R)) := by simp
    have hratio_le : (G.card : ℝ) * (Real.sqrt (R ^ 2 - r ^ 2) / R) ≤ (Gᶜ.card : ℝ) := by
      linarith
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hsqrt_nn : 0 ≤ Real.sqrt (R ^ 2 - r ^ 2) := Real.sqrt_nonneg _
    have hmain : (1 - α) * Real.sqrt (R ^ 2 - r ^ 2) ≤ α * R := by
      have h1 : (1 - α) * (K : ℝ) * (Real.sqrt (R ^ 2 - r ^ 2) / R) ≤ α * (K : ℝ) := by
        calc (1 - α) * (K : ℝ) * (Real.sqrt (R ^ 2 - r ^ 2) / R)
            ≤ (G.card : ℝ) * (Real.sqrt (R ^ 2 - r ^ 2) / R) :=
              mul_le_mul_of_nonneg_right hmaj (div_nonneg hsqrt_nn hRpos.le)
          _ ≤ (Gᶜ.card : ℝ) := hratio_le
          _ ≤ α * (K : ℝ) := hGc_le
      have h2 : (1 - α) * (Real.sqrt (R ^ 2 - r ^ 2) / R) ≤ α := by nlinarith [hKpos]
      have h3 := mul_le_mul_of_nonneg_right h2 hRpos.le
      rw [mul_assoc, div_mul_cancel₀ _ hRpos.ne'] at h3
      exact h3
    have hsq : (1 - α) ^ 2 * (R ^ 2 - r ^ 2) ≤ α ^ 2 * R ^ 2 := by
      have h1 : 0 ≤ (1 - α) * Real.sqrt (R ^ 2 - r ^ 2) :=
        mul_nonneg (by linarith) hsqrt_nn
      have h := pow_le_pow_left₀ h1 hmain 2
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hr hRgt.le 2)), mul_pow] at h
      exact h
    have hR2 : (1 - 2 * α) * R ^ 2 ≤ (1 - α) ^ 2 * r ^ 2 := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos]
    have hsq_fin : (R * Real.sqrt (1 - 2 * α)) ^ 2 ≤ ((1 - α) * r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h12.le, mul_pow]; linarith
    have hnn_l : 0 ≤ R * Real.sqrt (1 - 2 * α) := mul_nonneg hRpos.le hsqrt_pos.le
    have hnn_r : 0 ≤ (1 - α) * r := mul_nonneg (by linarith) hr
    nlinarith [hsq_fin, hnn_l, hnn_r]

/-- **Existence of a geometric median in ANY real Hilbert space (`8.11`, `[minsker2015]`).**
No `FiniteDimensional` hypothesis is needed: orthogonal projection onto the finite-dimensional
subspace `Submodule.span ℝ (Set.range z)` cannot increase any distance `‖x - z j‖`, and
`geomMedianObj z` is continuous and coercive on that finite-dimensional subspace. -/
@[folklore, nolint taxonomy]
theorem geomMedian_exists_of_hilbert {K : ℕ} (hK : 0 < K) (z : Fin K → E) :
    ∃ m : E, IsGeomMedian z m := by
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range z)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range z)
  let zS : Fin K → S := fun j ↦ ⟨z j, Submodule.subset_span (Set.mem_range_self j)⟩
  let gS : S → ℝ := fun x ↦ ∑ j : Fin K, ‖x - zS j‖
  have hcont : Continuous gS :=
    continuous_finsetSum _ fun j _ ↦ continuous_norm.comp (continuous_id.sub continuous_const)
  let M : ℝ := gS 0
  let R : ℝ := M + ∑ j : Fin K, ‖zS j‖
  have hR_nn : 0 ≤ R := add_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)
    (sum_nonneg fun _ _ ↦ norm_nonneg _)
  let B : Set S := Metric.closedBall 0 R
  have hB_compact : IsCompact B := isCompact_closedBall (0 : S) R
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self hR_nn⟩
  obtain ⟨mS, _, hmS⟩ := hB_compact.exists_isMinOn hB_ne hcont.continuousOn
  have hmS_global : ∀ x : S, gS mS ≤ gS x := by
    intro x
    by_cases hx : x ∈ B
    · exact hmS hx
    · have hgt : R < ‖x‖ := by
        simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
      have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
      have hgx : M ≤ gS x := by
        have htri : ∑ j : Fin K, (‖x‖ - ‖zS j‖) ≤ gS x := sum_le_sum fun j _ ↦ by
          have := norm_sub_le (x - zS j) (-zS j)
          simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
          linarith
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at htri
        have hmul : ‖x‖ ≤ (K : ℝ) * ‖x‖ := by nlinarith [norm_nonneg x]
        have hM_nn : 0 ≤ M := sum_nonneg fun _ _ ↦ norm_nonneg _
        have hsum_nn : 0 ≤ ∑ j : Fin K, ‖zS j‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
        have hKmul : ∑ j : Fin K, ‖zS j‖ ≤ (K : ℝ) * ‖x‖ - M := by
          have h1 : R < ‖x‖ := hgt
          have h2 : M + ∑ j : Fin K, ‖zS j‖ < ‖x‖ := h1
          linarith
        linarith
      exact (hmS (Metric.mem_closedBall_self hR_nn)).trans hgx
  refine ⟨(mS : E), fun x ↦ ?_⟩
  let px : S := S.orthogonalProjectionOnto x
  have hproj_le : geomMedianObj z (px : E) ≤ geomMedianObj z x := by
    dsimp [geomMedianObj]
    refine sum_le_sum fun j _ ↦ ?_
    have hpyth : ‖x - z j‖ ^ 2 = ‖x - (px : E)‖ ^ 2 + ‖(px : E) - z j‖ ^ 2 := by
      have hrew : x - z j = (x - (px : E)) + ((px : E) - z j) := by abel
      rw [hrew, norm_add_sq_real]
      have horth : ⟪x - (px : E), (px : E) - z j⟫_ℝ = 0 := by
        have hmem : (px : E) - z j ∈ S :=
          S.sub_mem px.2 (Submodule.subset_span (Set.mem_range_self j))
        have hsub_orth : x - (px : E) ∈ Sᗮ := S.sub_starProjection_mem_orthogonal x
        rw [real_inner_comm]
        exact hsub_orth ((px : E) - z j) hmem
      rw [horth, mul_zero, add_zero]
    have hsq : ‖(px : E) - z j‖ ^ 2 ≤ ‖x - z j‖ ^ 2 := by linarith [sq_nonneg ‖x - (px : E)‖]
    nlinarith [norm_nonneg ((px : E) - z j), norm_nonneg (x - z j)]
  have hmin_eq : geomMedianObj z (mS : E) = gS mS := rfl
  have hpx_eq : geomMedianObj z (px : E) = gS px := rfl
  exact (hmin_eq.trans_le (hmS_global px)).trans (hpx_eq.symm.trans_le hproj_le)

/-- **Uniqueness of the geometric median for noncollinear points in any real Hilbert space.**
If there is no affine line containing all points `z : Fin K → E`, then `geomMedianObj z` is
strictly convex and its minimizer is unique. -/
@[folklore, nolint taxonomy]
theorem geomMedian_unique_of_noncollinear {K : ℕ} {z : Fin K → E} {m₁ m₂ : E}
    (hm₁ : IsGeomMedian z m₁) (hm₂ : IsGeomMedian z m₂)
    (hnc : ¬ ∃ (a b : E), ∀ j : Fin K, ∃ t : ℝ, z j = a + t • b) :
    m₁ = m₂ := by
  by_contra hne
  let d : E := m₂ - m₁
  let mid : E := (2 : ℝ)⁻¹ • (m₁ + m₂)
  have hnonline : ∃ j : Fin K, ¬ ∃ t : ℝ, z j = m₁ + t • d := by
    by_contra hall; push Not at hall; exact hnc ⟨m₁, d, hall⟩
  obtain ⟨j₀, hj₀⟩ := hnonline
  have hle_all : ∀ j : Fin K, ‖mid - z j‖ ≤ (‖m₁ - z j‖ + ‖m₂ - z j‖) / 2 := fun j ↦ by
    have : mid - z j = (2 : ℝ)⁻¹ • ((m₁ - z j) + (m₂ - z j)) := by
      dsimp [mid]; module
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
    linarith [norm_add_le (m₁ - z j) (m₂ - z j)]
  have hlt_j0 : ‖mid - z j₀‖ < (‖m₁ - z j₀‖ + ‖m₂ - z j₀‖) / 2 := by
    let u := m₁ - z j₀
    let v := m₂ - z j₀
    have hmid_eq : mid - z j₀ = (2 : ℝ)⁻¹ • (u + v) := by dsimp [mid, u, v]; module
    rw [hmid_eq, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
    have hstrict : ‖u + v‖ < ‖u‖ + ‖v‖ := by
      have hle := norm_add_le u v
      by_contra hge
      have heq : ‖u + v‖ = ‖u‖ + ‖v‖ := le_antisymm hle (not_lt.mp hge)
      have hsq : ⟪u, v⟫_ℝ = ‖u‖ * ‖v‖ := by
        have h1 : ‖u + v‖ ^ 2 = (‖u‖ + ‖v‖) ^ 2 := by rw [heq]
        rw [norm_add_sq_real] at h1; linarith
      have hu_ne : u ≠ 0 := fun h0 ↦
        hj₀ ⟨0, by simp only [zero_smul, add_zero]; exact (sub_eq_zero.mp h0).symm⟩
      have hv_ne : v ≠ 0 := fun h0 ↦ hj₀ ⟨1, by
        have h1 : m₂ = z j₀ := sub_eq_zero.mp h0
        dsimp [d]; rw [one_smul, add_sub_cancel]; exact h1.symm⟩
      have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have hcol : ‖‖v‖ • u - ‖u‖ • v‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
          Real.norm_of_nonneg hvpos.le, Real.norm_of_nonneg hupos.le, hsq]
        simp only [conj_trivial]; ring
      have heqv : ‖v‖ • u = ‖u‖ • v := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
      have hsub : ‖u‖ • d = (‖v‖ - ‖u‖) • u := by
        have hvd : d = v - u := by dsimp [d, u, v]; abel
        rw [hvd, smul_sub, ← heqv, sub_smul]
      have hvu_ne : ‖v‖ - ‖u‖ ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hsub
        have hd0 : d = 0 := (smul_eq_zero.mp hsub).resolve_left hupos.ne'
        exact hne (sub_eq_zero.mp hd0).symm
      exact hj₀ ⟨-‖u‖ / (‖v‖ - ‖u‖), by
        have h1 : d = ((‖v‖ - ‖u‖) / ‖u‖) • u := by
          have := congrArg (‖u‖⁻¹ • ·) hsub
          simp only [smul_smul, inv_mul_cancel₀ hupos.ne', one_smul] at this
          simpa [div_eq_inv_mul] using this
        rw [h1, smul_smul]
        have hcoef : -‖u‖ / (‖v‖ - ‖u‖) * ((‖v‖ - ‖u‖) / ‖u‖) = -1 := by
          field_simp [hupos.ne', hvu_ne]
        rw [hcoef, neg_one_smul]; dsimp [u]; abel⟩
    linarith
  have hsum_lt : geomMedianObj z mid < (geomMedianObj z m₁ + geomMedianObj z m₂) / 2 := by
    dsimp [geomMedianObj]
    calc ∑ j : Fin K, ‖mid - z j‖
        < ∑ j : Fin K, (‖m₁ - z j‖ + ‖m₂ - z j‖) / 2 :=
          sum_lt_sum (fun j _ ↦ hle_all j) ⟨j₀, mem_univ j₀, hlt_j0⟩
      _ = (∑ j : Fin K, ‖m₁ - z j‖ + ∑ j : Fin K, ‖m₂ - z j‖) / 2 := by
          rw [← sum_div, sum_add_distrib]
  linarith [hm₁ mid, hm₂ mid]

end GeomMedianHilbert

section MoMConcentration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma integral_finset_prod_eq_of_iIndepFun [IsProbabilityMeasure μ]
    {ι : Type*} {Y : ι → Ω → ℝ} {B : ℝ}
    (_hB : 0 ≤ B)
    (hmeas : ∀ i, Measurable (Y i))
    (hbd : ∀ i ω, ‖Y i ω‖ ≤ B)
    (hind : iIndepFun Y μ) (s : Finset ι) :
    ∫ ω, ∏ i ∈ s, Y i ω ∂μ = ∏ i ∈ s, ∫ ω, Y i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hmul_eq : (fun ω ↦ ∏ i ∈ insert a s, Y i ω) =
        fun ω ↦ Y a ω * ∏ i ∈ s, Y i ω := by
      ext ω; exact Finset.prod_insert ha
    rw [hmul_eq, Finset.prod_insert ha]
    have hind_as : IndepFun (Y a) (fun ω ↦ ∏ i ∈ s, Y i ω) μ := by
      have h := (hind.indepFun_finsetProd_of_notMem hmeas ha).symm
      exact h.congr Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun ω ↦ by
        simp [Finset.prod_apply])
    have hpa : Integrable (Y a) μ :=
      Integrable.of_bound (hmeas a).aestronglyMeasurable B (ae_of_all _ (hbd a))
    have hps : Integrable (fun ω ↦ ∏ i ∈ s, Y i ω) μ :=
      Integrable.of_bound (Finset.measurable_prod s fun i _ ↦ hmeas i).aestronglyMeasurable
        (B ^ s.card) (ae_of_all _ fun ω ↦ by
          rw [norm_prod]
          have hle : ∏ i ∈ s, ‖Y i ω‖ ≤ ∏ _i ∈ s, B := by
            gcongr with i _
            exact hbd i ω
          simpa using hle)
    have heq := hind_as.integral_mul_eq_mul_integral
      (hmeas a).aestronglyMeasurable
      (Finset.measurable_prod s fun i _ ↦ hmeas i).aestronglyMeasurable
    exact heq.trans (by rw [ih])

/-- **Self-contained multiplicative Chernoff bound for independent bad-block events.**
If `A : Fin K → Set Ω` are mutually independent measurable events each with `μ.real (A j) ≤ 1/8`,
then `μ.real {ω | (3 / 8) * K ≤ ∑ j, (A j).indicator 1 ω} ≤ exp (-K / 8)`. -/
@[folklore, nolint taxonomy]
lemma indep_bad_blocks_chernoff_le [IsProbabilityMeasure μ] {K : ℕ}
    {A : Fin K → Set Ω}
    (hmeas : ∀ j, MeasurableSet (A j))
    (hindep : iIndepSet A μ)
    (hp : ∀ j, μ.real (A j) ≤ 1 / 8) :
    μ.real {ω | (3 / 8 : ℝ) * (K : ℝ) ≤ ∑ j : Fin K, (A j).indicator (fun _ ↦ (1 : ℝ)) ω} ≤
      Real.exp (-(K : ℝ) / 8) := by
  classical
  let lam : ℝ := Real.log 3
  have hlam_pos : 0 < lam := Real.log_pos (by norm_num)
  have hlam_gt1 : 1 < lam := by
    have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    simpa [lam] using Real.log_lt_log (Real.exp_pos 1) he3
  let X : Fin K → Ω → ℝ := fun j ω ↦ (A j).indicator (fun _ ↦ (1 : ℝ)) ω
  let Y : Fin K → Ω → ℝ := fun j ω ↦ Real.exp (lam * X j ω)
  have hX_meas (j : Fin K) : Measurable (X j) := measurable_const.indicator (hmeas j)
  have hY_meas (j : Fin K) : Measurable (Y j) := ((hX_meas j).const_mul lam).exp
  have hY_nn (j : Fin K) (ω : Ω) : 0 ≤ Y j ω := (Real.exp_pos _).le
  have hY_bd (j : Fin K) (ω : Ω) : Y j ω ≤ 3 := by
    dsimp [Y, X]
    by_cases h : ω ∈ A j
    · simp [h, lam, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    · simp [h]
  have hY_indep : iIndepFun Y μ :=
    (hindep.iIndepFun_indicator (β := ℝ)).comp (fun _ x ↦ Real.exp (lam * x))
      (fun _ ↦ (measurable_const.mul measurable_id).exp)
  have hY_mgf (j : Fin K) : ∫ ω, Y j ω ∂μ ≤ Real.exp (1 / 4 : ℝ) := by
    have hrew (ω : Ω) : Y j ω = 1 + (A j).indicator (fun _ ↦ (2 : ℝ)) ω := by
      dsimp [Y, X]
      by_cases h : ω ∈ A j
      · simp [h, lam, Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num
      · simp [h]
    have hint : ∫ ω, Y j ω ∂μ = 1 + 2 * μ.real (A j) := by
      simp_rw [hrew]
      rw [integral_add (integrable_const 1) ((integrable_const 2).indicator (hmeas j)),
        integral_indicator_const 2 (hmeas j), integral_const]
      simp [smul_eq_mul, mul_comm]
    rw [hint]
    have h1 : 1 + 2 * μ.real (A j) ≤ 1 + 1 / 4 := by linarith [hp j]
    exact h1.trans (by linarith [Real.add_one_le_exp (1 / 4 : ℝ)])
  have hsum_eq (ω : Ω) : ∑ j : Fin K, X j ω =
      ((Finset.univ.filter fun j : Fin K ↦ ω ∈ A j).card : ℝ) := by
    simp [X, Set.indicator_apply, sum_boole]
  have hprod_eq (ω : Ω) : Real.exp (lam * ∑ j : Fin K, X j ω) = ∏ j : Fin K, Y j ω := by
    rw [mul_sum, Real.exp_sum]
  have hprod_int_eq : ∫ ω, ∏ j : Fin K, Y j ω ∂μ = ∏ j : Fin K, ∫ ω, Y j ω ∂μ :=
    integral_finset_prod_eq_of_iIndepFun (B := 3) (by norm_num) hY_meas
      (fun j ω ↦ by rw [Real.norm_of_nonneg (hY_nn j ω)]; exact hY_bd j ω) hY_indep Finset.univ
  have hprod_int_le : ∫ ω, ∏ j : Fin K, Y j ω ∂μ ≤ Real.exp ((K : ℝ) / 4) := by
    rw [hprod_int_eq]
    calc ∏ j : Fin K, ∫ ω, Y j ω ∂μ
        ≤ ∏ _j : Fin K, Real.exp (1 / 4 : ℝ) := by
          gcongr with j _
          exact hY_mgf j
      _ = Real.exp (1 / 4 : ℝ) ^ K := by simp
      _ = Real.exp ((K : ℝ) / 4) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hprod_integrable : Integrable (fun ω ↦ ∏ j : Fin K, Y j ω) μ :=
    Integrable.of_bound
      ((Finset.measurable_prod _ fun j _ ↦ hY_meas j).aestronglyMeasurable)
      ((3 : ℝ) ^ K) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ hY_nn j ω)]
        have hle : ∏ j : Fin K, Y j ω ≤ ∏ _j : Fin K, (3 : ℝ) := by
          gcongr with j _
          exact hY_bd j ω
        simpa using hle)
  have hmarkov : Real.exp (lam * ((3 / 8 : ℝ) * (K : ℝ))) *
      μ.real {ω | (3 / 8 : ℝ) * (K : ℝ) ≤ ∑ j : Fin K, X j ω} ≤
      ∫ ω, ∏ j : Fin K, Y j ω ∂μ := by
    let Ebad : Set Ω := {ω | (3 / 8 : ℝ) * (K : ℝ) ≤ ∑ j : Fin K, X j ω}
    have hE_m : MeasurableSet Ebad :=
      measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ ↦ hX_meas j)
    calc Real.exp (lam * ((3 / 8 : ℝ) * (K : ℝ))) * μ.real Ebad
        = ∫ ω, Ebad.indicator (fun _ ↦ Real.exp (lam * ((3 / 8 : ℝ) * (K : ℝ)))) ω ∂μ := by
          rw [integral_indicator_const _ hE_m, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, ∏ j : Fin K, Y j ω ∂μ :=
          integral_mono ((integrable_const _).indicator hE_m) hprod_integrable fun ω ↦ by
            rw [← hprod_eq ω]
            by_cases h : ω ∈ Ebad
            · simp only [Set.indicator_of_mem h]
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hlam_pos.le)
            · simp only [Set.indicator_of_notMem h]; exact (Real.exp_pos _).le
  have hexp_pos : 0 < Real.exp (lam * ((3 / 8 : ℝ) * (K : ℝ))) := Real.exp_pos _
  have hdiv : μ.real {ω | (3 / 8 : ℝ) * (K : ℝ) ≤ ∑ j : Fin K, X j ω} ≤
      Real.exp ((K : ℝ) / 4 - lam * ((3 / 8 : ℝ) * (K : ℝ))) := by
    rw [Real.exp_sub, le_div_iff₀ hexp_pos, mul_comm]
    exact hmarkov.trans hprod_int_le
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  have hKnn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith [hlam_gt1, hKnn]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- **Hilbert-space median-of-means geometric-median concentration under finite variance (`8.11`,
`[minsker2015]`).**
Given `K` mutually independent block estimators `Z_j : Ω → E` on any real Hilbert space `E` with
`∫ ω, ‖Z_j ω - c‖² ∂μ ≤ σB²` and a geometric median `m̂ ω` of `(Z_0 ω, …, Z_{K-1} ω)`,
satisfies the sub-Gaussian tail bound:
`μ.real {ω | 4 * σB < ‖m̂ ω - c‖} ≤ exp (-K / 8)`.

This differs from `[minsker2015]` by stating the concentration bound directly for independent
block estimators with finite second moment on arbitrary real Hilbert spaces. -/
@[main_result, nolint taxonomy,
  cite minsker2015 "Theorem 3.1 (Median-of-means geometric median)" (relation := adapted)]
theorem mom_geom_median_subgaussian_bound [IsProbabilityMeasure μ] {K : ℕ}
    (hK : 0 < K) {Z : Fin K → Ω → E} {m : Ω → E} {c : E} {σB : ℝ}
    (hσB : 0 ≤ σB)
    (hZm : ∀ j, Measurable (Z j))
    (hZ_ind : iIndepFun Z μ)
    (hZ_int : ∀ j, Integrable (fun ω ↦ ‖Z j ω - c‖ ^ 2) μ)
    (hZ_var : ∀ j, ∫ ω, ‖Z j ω - c‖ ^ 2 ∂μ ≤ σB ^ 2)
    (hm : ∀ ω, IsGeomMedian (fun j ↦ Z j ω) (m ω)) :
    μ.real {ω | 4 * σB < ‖m ω - c‖} ≤ Real.exp (-(K : ℝ) / 8) := by
  let r : ℝ := Real.sqrt 8 * σB
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  let A : Fin K → Set Ω := fun j ↦ {ω | r < ‖Z j ω - c‖}
  have hA_m (j : Fin K) : MeasurableSet (A j) :=
    measurableSet_lt measurable_const ((continuous_id.sub continuous_const).norm.measurable.comp
      (hZm j))
  have hA_ind : iIndepSet A μ := by
    refine iIndepSet_iff_meas_biInter hA_m |>.mpr fun S ↦ ?_
    have hB_m : MeasurableSet ({v : E | r < ‖v - c‖} : Set E) :=
      measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable
    exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp hZ_ind S
      (sets := fun _ ↦ {v : E | r < ‖v - c‖}) (fun _ _ ↦ hB_m)
  have hA_prob (j : Fin K) : μ.real (A j) ≤ 1 / 8 := by
    by_cases h0 : σB = 0
    · have hzero : ∫ ω, ‖Z j ω - c‖ ^ 2 ∂μ = 0 :=
        le_antisymm (by simpa [h0] using hZ_var j) (integral_nonneg fun _ ↦ sq_nonneg _)
      have hae : (fun ω ↦ ‖Z j ω - c‖ ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (hZ_int j)).mp hzero
      have hsub : A j ≤ᵐ[μ] (∅ : Set Ω) := by
        filter_upwards [hae] with ω hω hA
        have hpos : 0 < ‖Z j ω - c‖ := by simpa [A, r, h0] using hA
        have : ‖Z j ω - c‖ ^ 2 = 0 := hω
        nlinarith
      have hzero_m : μ.real (A j) = 0 :=
        le_antisymm ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans
          (by simp)) ENNReal.toReal_nonneg
      rw [hzero_m]; norm_num
    · have hσpos : 0 < σB := lt_of_le_of_ne hσB (Ne.symm h0)
      have hmark : r ^ 2 * μ.real (A j) ≤ ∫ ω, ‖Z j ω - c‖ ^ 2 ∂μ := by
        calc r ^ 2 * μ.real (A j)
            = ∫ ω, (A j).indicator (fun _ ↦ r ^ 2) ω ∂μ := by
              rw [integral_indicator_const _ (hA_m j), smul_eq_mul, mul_comm]
          _ ≤ ∫ ω, ‖Z j ω - c‖ ^ 2 ∂μ :=
              integral_mono ((integrable_const _).indicator (hA_m j)) (hZ_int j) fun ω ↦ by
                by_cases h : ω ∈ A j
                · simp only [Set.indicator_of_mem h]
                  exact pow_le_pow_left₀ hr_nn (le_of_lt h) 2
                · simp only [Set.indicator_of_notMem h]; exact sq_nonneg _
      have hr2_eq : r ^ 2 = 8 * σB ^ 2 := by dsimp [r]; rw [mul_pow, h8]
      have hbd := hmark.trans (hZ_var j)
      rw [hr2_eq] at hbd
      nlinarith [sq_pos_of_pos hσpos]
  have hsub : {ω | 4 * σB < ‖m ω - c‖} ⊆
      {ω | (3 / 8 : ℝ) * (K : ℝ) ≤ ∑ j : Fin K, (A j).indicator (fun _ ↦ (1 : ℝ)) ω} := by
    classical
    intro ω hω
    by_contra hlt
    have hsum_card : ∑ j : Fin K, (A j).indicator (fun _ ↦ (1 : ℝ)) ω =
        ((Finset.univ.filter fun j : Fin K ↦ ω ∈ A j).card : ℝ) := by
      simp [Set.indicator_apply, sum_boole]
    have hlt' : ((Finset.univ.filter fun j : Fin K ↦ ω ∈ A j).card : ℝ) <
        (3 / 8 : ℝ) * (K : ℝ) := by rw [← hsum_card]; exact not_le.mp hlt
    let G := Finset.univ.filter fun j : Fin K ↦ ‖Z j ω - c‖ ≤ r
    have hcomp : Gᶜ = Finset.univ.filter fun j : Fin K ↦ ω ∈ A j := by
      ext j; simp [G, A, not_le]
    have hcard : (G.card : ℝ) + (Gᶜ.card : ℝ) = (K : ℝ) := by
      exact_mod_cast (G.card_add_card_compl.trans (by simp))
    have hmaj : (1 - (3 / 8 : ℝ)) * (K : ℝ) ≤ (G.card : ℝ) := by
      rw [hcomp] at hcard; linarith
    have hgm := geom_median_majority_ball_bound_hilbert hK hr_nn (by norm_num : (0 : ℝ) ≤ 3 / 8)
      (by norm_num : (3 / 8 : ℝ) < 1 / 2) (hm ω) hmaj
    have hconst : ((1 - (3 / 8 : ℝ)) / Real.sqrt (1 - 2 * (3 / 8 : ℝ))) * r ≤ 4 * σB := by
      have hsq4 : Real.sqrt (1 - 2 * (3 / 8 : ℝ)) = 1 / 2 := by
        rw [show (1 - 2 * (3 / 8 : ℝ)) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq4]; dsimp [r]
      have h8_le : Real.sqrt 8 ≤ 3 := by
        calc Real.sqrt 8 ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by norm_num)
          _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      nlinarith [hσB]
    exact not_le_of_gt hω (hgm.trans hconst)
  exact (measureReal_mono hsub).trans (indep_bad_blocks_chernoff_le hA_m hA_ind hA_prob)

/-- **Heavy-tailed `p ∈ (1, 2]` median-of-means geometric-median concentration (`8.11`,
`[minsker2015]`).**
Assumes only finite `p`-th moment `∫ ω, ‖Z_j ω - c‖ ^ p ∂μ ≤ vB` (NO finite variance when `p < 2`!)
for `K` mutually independent block estimators on any real Hilbert space `E`, achieving exponential
failure probability `exp(-K / 8)` with radius `(5 / 4) * (8 * vB) ^ (1 / p)`.

This differs from `[minsker2015]` by extending the Hilbert-space MoM-GM concentration bound to
general `p`-th moments (`p ∈ (1, 2]`) via Markov's inequality. -/
@[main_result, nolint taxonomy,
  cite minsker2015 "Section 3 (Heavy-tailed geometric median estimation)" (relation := adapted)]
theorem mom_geom_median_heavy_tailed_bound [IsProbabilityMeasure μ] {K : ℕ}
    (hK : 0 < K) {Z : Fin K → Ω → E} {m : Ω → E} {c : E} {p vB : ℝ}
    (hp : 1 < p) (hvB : 0 ≤ vB)
    (hZm : ∀ j, Measurable (Z j))
    (hZ_ind : iIndepFun Z μ)
    (hZ_int : ∀ j, Integrable (fun ω ↦ ‖Z j ω - c‖ ^ p) μ)
    (hZ_pmom : ∀ j, ∫ ω, ‖Z j ω - c‖ ^ p ∂μ ≤ vB)
    (hm : ∀ ω, IsGeomMedian (fun j ↦ Z j ω) (m ω)) :
    μ.real {ω | (5 / 4 : ℝ) * (8 * vB) ^ (1 / p) < ‖m ω - c‖} ≤ Real.exp (-(K : ℝ) / 8) := by
  have hp_pos : 0 < p := by linarith
  let r : ℝ := (8 * vB) ^ (1 / p)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg (by positivity) _
  let A : Fin K → Set Ω := fun j ↦ {ω | r < ‖Z j ω - c‖}
  have hA_m (j : Fin K) : MeasurableSet (A j) :=
    measurableSet_lt measurable_const ((continuous_id.sub continuous_const).norm.measurable.comp
      (hZm j))
  have hA_ind : iIndepSet A μ := by
    refine iIndepSet_iff_meas_biInter hA_m |>.mpr fun S ↦ ?_
    have hB_m : MeasurableSet ({v : E | r < ‖v - c‖} : Set E) :=
      measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable
    exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp hZ_ind S
      (sets := fun _ ↦ {v : E | r < ‖v - c‖}) (fun _ _ ↦ hB_m)
  have hA_prob (j : Fin K) : μ.real (A j) ≤ 1 / 8 := by
    by_cases h0 : vB = 0
    · have hzero : ∫ ω, ‖Z j ω - c‖ ^ p ∂μ = 0 :=
        le_antisymm (by simpa [h0] using hZ_pmom j)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      have hae : (fun ω ↦ ‖Z j ω - c‖ ^ p) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (hZ_int j)).mp hzero
      have hsub : A j ≤ᵐ[μ] (∅ : Set Ω) := by
        filter_upwards [hae] with ω hω hA
        have hpos : 0 < ‖Z j ω - c‖ := by
          have hr0 : r = 0 := by
            dsimp [r]; rw [h0, mul_zero, Real.zero_rpow (one_div_pos.mpr hp_pos).ne']
          have hmem : r < ‖Z j ω - c‖ := hA
          linarith
        have hrpos : 0 < ‖Z j ω - c‖ ^ p := Real.rpow_pos_of_pos hpos p
        have : ‖Z j ω - c‖ ^ p = 0 := hω
        linarith
      have hzm : μ.real (A j) = 0 :=
        le_antisymm ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans
          (by simp)) ENNReal.toReal_nonneg
      rw [hzm]; norm_num
    · have hvpos : 0 < vB := lt_of_le_of_ne hvB (Ne.symm h0)
      have hrp_eq : r ^ p = 8 * vB := by
        dsimp [r]
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 8 * vB),
          one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have hmark : r ^ p * μ.real (A j) ≤ ∫ ω, ‖Z j ω - c‖ ^ p ∂μ := by
        calc r ^ p * μ.real (A j)
            = ∫ ω, (A j).indicator (fun _ ↦ r ^ p) ω ∂μ := by
              rw [integral_indicator_const _ (hA_m j), smul_eq_mul, mul_comm]
          _ ≤ ∫ ω, ‖Z j ω - c‖ ^ p ∂μ :=
              integral_mono ((integrable_const _).indicator (hA_m j)) (hZ_int j) fun ω ↦ by
                by_cases h : ω ∈ A j
                · simp only [Set.indicator_of_mem h]
                  exact Real.rpow_le_rpow hr_nn (le_of_lt h) hp_pos.le
                · simp only [Set.indicator_of_notMem h]
                  exact Real.rpow_nonneg (norm_nonneg _) _
      have hbd := hmark.trans (hZ_pmom j)
      rw [hrp_eq] at hbd
      nlinarith [hvpos]
  have hsub : {ω | (5 / 4 : ℝ) * r < ‖m ω - c‖} ⊆
      {ω | (3 / 8 : ℝ) * (K : ℝ) ≤ ∑ j : Fin K, (A j).indicator (fun _ ↦ (1 : ℝ)) ω} := by
    classical
    intro ω hω
    by_contra hlt
    have hsum_card : ∑ j : Fin K, (A j).indicator (fun _ ↦ (1 : ℝ)) ω =
        ((Finset.univ.filter fun j : Fin K ↦ ω ∈ A j).card : ℝ) := by
      simp [Set.indicator_apply, sum_boole]
    have hlt' : ((Finset.univ.filter fun j : Fin K ↦ ω ∈ A j).card : ℝ) <
        (3 / 8 : ℝ) * (K : ℝ) := by rw [← hsum_card]; exact not_le.mp hlt
    let G := Finset.univ.filter fun j : Fin K ↦ ‖Z j ω - c‖ ≤ r
    have hcomp : Gᶜ = Finset.univ.filter fun j : Fin K ↦ ω ∈ A j := by
      ext j; simp [G, A, not_le]
    have hcard : (G.card : ℝ) + (Gᶜ.card : ℝ) = (K : ℝ) := by
      exact_mod_cast (G.card_add_card_compl.trans (by simp))
    have hmaj : (1 - (3 / 8 : ℝ)) * (K : ℝ) ≤ (G.card : ℝ) := by
      rw [hcomp] at hcard; linarith
    have hgm := geom_median_majority_ball_bound_hilbert hK hr_nn (by norm_num : (0 : ℝ) ≤ 3 / 8)
      (by norm_num : (3 / 8 : ℝ) < 1 / 2) (hm ω) hmaj
    have hconst : (1 - (3 / 8 : ℝ)) / Real.sqrt (1 - 2 * (3 / 8 : ℝ)) = 5 / 4 := by
      have hsq4 : Real.sqrt (1 - 2 * (3 / 8 : ℝ)) = 1 / 2 := by
        rw [show (1 - 2 * (3 / 8 : ℝ)) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq4]; norm_num
    rw [hconst] at hgm
    exact not_le_of_gt hω hgm
  exact (measureReal_mono hsub).trans (indep_bad_blocks_chernoff_le hA_m hA_ind hA_prob)

/-- **1D scalar median-of-means sub-Gaussian concentration (`8.11`, `[lugosi2019]`).**
On `ℝ`, `geom_median_majority_ball_bound_hilbert` recovers the classical median deviation bound:
for `K` independent block means with `∫ ω, (Z_j ω - c)² ∂μ ≤ σ² / m`, the median-of-means
estimator satisfies `μ.real {ω | 4 * σ / √m < |m̂ ω - c|} ≤ exp(-K / 8)`.

This differs from `[lugosi2019]` by deriving the scalar median-of-means bound directly as a
special case of the Hilbert-space geometric-median concentration theorem. -/
@[main_result, nolint taxonomy,
  cite lugosi2019 "Theorem 2 (Median-of-means sub-Gaussian bound)" (relation := adapted)]
theorem mom_scalar_subgaussian_bound [IsProbabilityMeasure μ] {K m : ℕ}
    (hK : 0 < K) (hm_pos : 0 < m)
    {Z : Fin K → Ω → ℝ} {med : Ω → ℝ} {c σ : ℝ}
    (hσ : 0 ≤ σ)
    (hZm : ∀ j, Measurable (Z j))
    (hZ_ind : iIndepFun Z μ)
    (hZ_int : ∀ j, Integrable (fun ω ↦ (Z j ω - c) ^ 2) μ)
    (hZ_var : ∀ j, ∫ ω, (Z j ω - c) ^ 2 ∂μ ≤ σ ^ 2 / (m : ℝ))
    (hmed : ∀ ω, IsGeomMedian (fun j ↦ Z j ω) (med ω)) :
    μ.real {ω | 4 * σ / Real.sqrt (m : ℝ) < |med ω - c|} ≤ Real.exp (-(K : ℝ) / 8) := by
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)
  have hvar' : ∀ j, ∫ ω, ‖Z j ω - c‖ ^ 2 ∂μ ≤ (σ / Real.sqrt (m : ℝ)) ^ 2 := fun j ↦ by
    have h1 : (fun ω ↦ ‖Z j ω - c‖ ^ 2) = fun ω ↦ (Z j ω - c) ^ 2 := by
      ext ω; simp [Real.norm_eq_abs]
    rw [h1, div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    exact hZ_var j
  have hint' : ∀ j, Integrable (fun ω ↦ ‖Z j ω - c‖ ^ 2) μ := fun j ↦ by
    simpa [Real.norm_eq_abs] using hZ_int j
  have h := mom_geom_median_subgaussian_bound hK (div_nonneg hσ hsqrt_pos.le)
    hZm hZ_ind hint' hvar' hmed
  simpa [Real.norm_eq_abs, mul_div_assoc] using h

end MoMConcentration

end OptimizationDynamics.StochasticOptimization
