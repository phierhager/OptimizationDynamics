/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.SubdiffKL
import OptimizationDynamics.Convergence.Descent.KurdykaLojasiewicz
import OptimizationDynamics.Convergence.Descent.SubdiffKL
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Descent
import OptimizationDynamics.Sequences.ImplicitPowerDescent

/-!
# KL rates with standard new-iterate relative error

The objective recurrence uses a power of the new gap. A quantitative finite-length
bound transfers objective decay to distances. Compact local KL constructs the critical
limit before any rate is asserted about it.
-/

public section

open Filter Set Topology
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamics

section Metric

variable {X : Type*} [MetricSpace X]

/-- **Quantitative KL distance bound.** A convergent sufficient-decrease trajectory with
standard new-iterate relative error has tail distance bounded by twice its current step
plus `b / a` times the desingularized new energy gap.
This differs from [attouch2013], Theorem 2.9, by exposing the quantitative tail estimate
for an arbitrary metric trajectory with a supplied limit; existence of critical limits is
handled separately by the intrinsic compact-attraction theorem. -/
@[main_result, cite attouch2013 "Theorem 2.9, tail estimate" (relation := adapted),
  convergence (problem := kurdykaLojasiewicz) (algorithm := sufficientDecrease)
    (mode := lastIterate) (rate := "Quantitative finite-length tail")]
theorem kurdykaLojasiewicz_distance_bound
    {x : ℕ → X} {z : X} {E slope : ℕ → ℝ} {a b η : ℝ} {ψ : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hE : ∀ n, 0 ≤ E n)
    (hdec : ∀ n, a * dist (x n) (x (n + 1)) ^ 2 ≤ E n - E (n + 1))
    (herr : ∀ n, slope (n + 1) ≤ b * dist (x n) (x (n + 1)))
    (hψ : IsDesingularizingOn η ψ) (hx : Tendsto x atTop (𝓝 z))
    (hkl : ∀ᶠ n in atTop, E (n + 1) < η ∧
      (0 < E (n + 1) → 1 ≤ deriv ψ (E (n + 1)) * slope (n + 1))) :
    ∃ N, ∀ n ≥ N, dist (x n) z ≤ 2 * dist (x n) (x (n + 1)) + b / a * ψ (E (n + 1)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hkl
  let d := fun n ↦ dist (x n) (x (n + 1))
  let V := fun n ↦ d n + b / a * ψ (E (n + 1))
  have hV : ∀ n ≥ N, 0 ≤ V n := fun n hn ↦
    add_nonneg dist_nonneg (mul_nonneg (div_nonneg hb.le ha.le)
      (hψ.nonneg ⟨hE _, (hN n hn).1⟩))
  have hVdec : ∀ n ≥ N, V (n + 1) + d (n + 1) ≤ V n := by
    intro n hn
    have hs := kurdykaLojasiewicz_step_bound ha hb hE hdec herr hψ.concaveOn
      (fun _ hr ↦ (hψ.differentiableAt hr).hasDerivAt)
      (fun _ hr ↦ (hψ.deriv_pos hr).le) n (hN n hn)
    dsimp only [V, d]
    linarith
  refine ⟨N, fun n hn ↦ ?_⟩
  have hpartial : ∀ m, dist (x (n + 1)) (x (n + 1 + m)) ≤ V n := by
    intro m
    have hsum := sum_range_le_add_sum_of_add_le_add
      (V := fun k ↦ V (n + k)) (a := fun k ↦ d (n + k + 1)) (p := fun _ ↦ 0)
      (fun k ↦ hV _ (hn.trans (Nat.le_add_right n k)))
      (fun k ↦ by
        simpa only [Nat.add_assoc, add_zero] using
          hVdec (n + k) (hn.trans (Nat.le_add_right n k))) m
    simp only [Finset.sum_const_zero, add_zero] at hsum
    have htri := dist_le_range_sum_dist (fun k ↦ x (n + 1 + k)) m
    simp only [Nat.add_zero] at htri
    have htri' : dist (x (n + 1)) (x (n + 1 + m)) ≤
        ∑ k ∈ Finset.range m, d (n + k + 1) := by
      simpa only [d, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htri
    exact htri'.trans hsum
  have hlim : Tendsto (fun m ↦ dist (x (n + 1)) (x (n + 1 + m))) atTop
      (𝓝 (dist (x (n + 1)) z)) := by
    have hs : Tendsto (fun m ↦ x (n + 1 + m)) atTop (𝓝 z) := by
      simpa only [Function.comp_def, Nat.add_comm] using hx.comp (tendsto_add_atTop_nat (n + 1))
    exact tendsto_const_nhds.dist hs
  have htail := le_of_tendsto hlim (Eventually.of_forall hpartial)
  calc dist (x n) z ≤ d n + dist (x (n + 1)) z := dist_triangle _ _ _
    _ ≤ d n + V n := by linarith only [htail]
    _ = 2 * dist (x n) (x (n + 1)) + b / a * ψ (E (n + 1)) := by dsimp [V, d]; ring

private lemma implicit_power_recurrence_of_kl
    {x : ℕ → X} {E slope : ℕ → ℝ} {a b η A θ : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hθ : θ < 1)
    (hdec : ∀ n, a * dist (x n) (x (n + 1)) ^ 2 ≤ E n - E (n + 1))
    (herr : ∀ n, slope (n + 1) ≤ b * dist (x n) (x (n + 1)))
    (hkl : ∀ᶠ n in atTop, E (n + 1) < η ∧
      (0 < E (n + 1) →
        1 ≤ deriv (lojasiewiczProfile A θ) (E (n + 1)) * slope (n + 1))) :
    ∀ᶠ n in atTop, 0 < E (n + 1) →
      E (n + 1) ^ (2 * θ) ≤ ((A * b) ^ 2 / a) * (E n - E (n + 1)) := by
  filter_upwards [hkl] with n hn hp
  have hk := hn.2 hp
  rw [deriv_lojasiewiczProfile hθ hp] at hk
  have hm := mul_le_mul_of_nonneg_left hk (Real.rpow_pos_of_pos hp θ).le
  have hcancel : E (n + 1) ^ θ * (A * E (n + 1) ^ (-θ) * slope (n + 1)) =
      A * slope (n + 1) := by
    calc _ = A * (E (n + 1) ^ θ * E (n + 1) ^ (-θ)) * slope (n + 1) := by ring
      _ = _ := by rw [← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero, mul_one]
  rw [mul_one, hcancel] at hm
  have hbound : E (n + 1) ^ θ ≤ A * b * dist (x n) (x (n + 1)) :=
    hm.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (herr n) hA.le)
  have hsquare := pow_le_pow_left₀ (Real.rpow_nonneg hp.le θ) hbound 2
  have hd : dist (x n) (x (n + 1)) ^ 2 ≤ (E n - E (n + 1)) / a :=
    (le_div_iff₀ ha).mpr (by simpa only [mul_comm a] using hdec n)
  calc
    E (n + 1) ^ (2 * θ) = (E (n + 1) ^ θ) ^ 2 := by
      rw [mul_comm 2 θ, Real.rpow_mul hp.le, Real.rpow_two]
    _ ≤ (A * b) ^ 2 * dist (x n) (x (n + 1)) ^ 2 := by simpa only [mul_pow] using hsquare
    _ ≤ (A * b) ^ 2 * ((E n - E (n + 1)) / a) :=
      mul_le_mul_of_nonneg_left hd (sq_nonneg _)
    _ = _ := by ring

/-- **KL objective rate trichotomy.** Standard new-iterate relative error and a power KL
inequality give finite termination at exponent zero, a geometric objective envelope for
exponents in `(0, 1/2]`, and order `n^(-1/(2θ-1))` above one half.
This differs from [paperlib2026p] by retaining the standard new-iterate subgradient bound
and proving the implicit scalar recurrence, without requiring convergence of the iterates
or importing foreign optimization or rate predicates. -/
@[main_result, cite paperlib2026p (relation := adapted),
  convergence (problem := kurdykaLojasiewicz) (algorithm := sufficientDecrease)
    (mode := lastIterate) (rate := "KL exponent objective trichotomy")]
theorem kurdykaLojasiewicz_objective_rate_trichotomy
    {x : ℕ → X} {E slope : ℕ → ℝ} {a b η A θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hθ : θ ∈ Ico 0 1)
    (hE : ∀ n, 0 ≤ E n) (hlim : Tendsto E atTop (𝓝 0))
    (hdec : ∀ n, a * dist (x n) (x (n + 1)) ^ 2 ≤ E n - E (n + 1))
    (herr : ∀ n, slope (n + 1) ≤ b * dist (x n) (x (n + 1)))
    (hkl : ∀ᶠ n in atTop, E (n + 1) < η ∧
      (0 < E (n + 1) →
        1 ≤ deriv (lojasiewiczProfile A θ) (E (n + 1)) * slope (n + 1))) :
    (θ = 0 → ∃ N, ∀ n, E (N + n) = 0) ∧
    (θ ∈ Ioc 0 (1 / 2) → ∃ q ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ N,
      ∀ n, E (N + n) ≤ K * q ^ n) ∧
    (θ ∈ Ioo (1 / 2) 1 → ∃ K > (0 : ℝ), ∃ N,
      ∀ n, E (N + n) ≤ K * ((n : ℝ) + 1) ^ (-(1 / (2 * θ - 1)))) := by
  have hrec := implicit_power_recurrence_of_kl ha hA hθ.2 hdec herr hkl
  have hC : 0 < (A * b) ^ 2 / a := div_pos (sq_pos_of_pos (mul_pos hA hb)) ha
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    apply implicitPowerDescent_finite_termination hC hE hlim
    simpa only [hzero, mul_zero, Real.rpow_zero] using hrec
  · intro hreg
    exact implicitPowerDescent_geometric_bound ⟨by linarith [hreg.1], by linarith [hreg.2]⟩
      hC hE hlim hrec
  · intro hreg
    exact implicitPowerDescent_polynomial_bound (by linarith [hreg.1]) hC hE hlim hrec

private lemma power_distance_bound_of_kl
    {x : ℕ → X} {z : X} {E slope : ℕ → ℝ} {a b η A θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hθ : θ ∈ Ico 0 1)
    (hE : ∀ n, 0 ≤ E n) (hlim : Tendsto E atTop (𝓝 0))
    (hdec : ∀ n, a * dist (x n) (x (n + 1)) ^ 2 ≤ E n - E (n + 1))
    (herr : ∀ n, slope (n + 1) ≤ b * dist (x n) (x (n + 1)))
    (hx : Tendsto x atTop (𝓝 z))
    (hkl : ∀ᶠ n in atTop, E (n + 1) < η ∧
      (0 < E (n + 1) →
        1 ≤ deriv (lojasiewiczProfile A θ) (E (n + 1)) * slope (n + 1))) :
    ∃ D > (0 : ℝ), ∃ N, ∀ n ≥ N,
      dist (x n) z ≤ D * E n ^ min (1 / 2 : ℝ) (1 - θ) := by
  have hη : 0 < η := by
    obtain ⟨n, hn⟩ := hkl.exists
    exact (hE (n + 1)).trans_lt hn.1
  obtain ⟨N, hN⟩ := kurdykaLojasiewicz_distance_bound ha hb hE hdec herr
    (isDesingularizingOn_lojasiewiczProfile hη hA hθ) hx hkl
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (eventually_le_nhds one_pos))
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hα : 0 < min (1 / 2 : ℝ) (1 - θ) := lt_min (by norm_num) h1θ
  let D : ℝ := 2 / Real.sqrt a + b / a * (A / (1 - θ))
  refine ⟨D, by dsimp [D]; positivity, max N M, fun n hn ↦ ?_⟩
  have hsmall := hM n ((le_max_right N M).trans hn)
  have hanti : E (n + 1) ≤ E n :=
    sub_nonneg.mp ((mul_nonneg ha.le (sq_nonneg _)).trans (hdec n))
  have hd2 : dist (x n) (x (n + 1)) ^ 2 ≤ E n / a := by
    rw [le_div_iff₀ ha]
    have hd := hdec n
    nlinarith [hE (n + 1)]
  have hd : dist (x n) (x (n + 1)) ≤ (1 / Real.sqrt a) * E n ^ (1 / 2 : ℝ) := by
    have hs := Real.le_sqrt_of_sq_le hd2
    rw [Real.sqrt_div (hE n), Real.sqrt_eq_rpow] at hs
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hs
  have hpow1 : E n ^ (1 / 2 : ℝ) ≤ E n ^ min (1 / 2 : ℝ) (1 - θ) :=
    Real.rpow_le_rpow_of_exponent_ge' (hE n) hsmall hα.le (min_le_left _ _)
  have hpow2 : E (n + 1) ^ (1 - θ) ≤ E n ^ min (1 / 2 : ℝ) (1 - θ) :=
    (Real.rpow_le_rpow (hE _) hanti h1θ.le).trans
      (Real.rpow_le_rpow_of_exponent_ge' (hE n) hsmall hα.le (min_le_right _ _))
  have hdα := hd.trans (mul_le_mul_of_nonneg_left hpow1 (by positivity))
  have hψ : lojasiewiczProfile A θ (E (n + 1)) ≤
      A / (1 - θ) * E n ^ min (1 / 2 : ℝ) (1 - θ) := by
    rw [lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ.2 (hE _)]
    exact mul_le_mul_of_nonneg_left hpow2 (div_nonneg hA.le h1θ.le)
  calc dist (x n) z ≤ 2 * dist (x n) (x (n + 1)) +
      b / a * lojasiewiczProfile A θ (E (n + 1)) := hN n ((le_max_left N M).trans hn)
    _ ≤ 2 * ((1 / Real.sqrt a) * E n ^ min (1 / 2 : ℝ) (1 - θ)) +
        b / a * (A / (1 - θ) * E n ^ min (1 / 2 : ℝ) (1 - θ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hdα zero_le_two)
        (mul_le_mul_of_nonneg_left hψ (div_nonneg hb.le ha.le))
    _ = D * E n ^ min (1 / 2 : ℝ) (1 - θ) := by dsimp [D]; ring

/-- **KL iterate rate trichotomy.** A power KL inequality and the standard new-iterate
relative-error bound give finite termination, geometric convergence, or the polynomial
distance order `n^(-(1-θ)/(2θ-1))`. The limit is supplied only for this quantitative theorem.
This differs from [paperlib2026p] by using the implicit objective recurrence and the
two-step finite-length estimate, so the relative error uses the preceding step. -/
@[main_result, cite paperlib2026p (relation := adapted),
  convergence (problem := kurdykaLojasiewicz) (algorithm := sufficientDecrease)
    (mode := lastIterate) (rate := "KL exponent iterate trichotomy")]
theorem kurdykaLojasiewicz_rate_trichotomy
    {x : ℕ → X} {z : X} {E slope : ℕ → ℝ} {a b η A θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hθ : θ ∈ Ico 0 1)
    (hE : ∀ n, 0 ≤ E n) (hlim : Tendsto E atTop (𝓝 0))
    (hdec : ∀ n, a * dist (x n) (x (n + 1)) ^ 2 ≤ E n - E (n + 1))
    (herr : ∀ n, slope (n + 1) ≤ b * dist (x n) (x (n + 1)))
    (hx : Tendsto x atTop (𝓝 z))
    (hkl : ∀ᶠ n in atTop, E (n + 1) < η ∧
      (0 < E (n + 1) →
        1 ≤ deriv (lojasiewiczProfile A θ) (E (n + 1)) * slope (n + 1))) :
    (θ = 0 → ∃ N, ∀ n, x (N + n) = z) ∧
    (θ ∈ Ioc 0 (1 / 2) → ∃ q ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ N,
      ∀ n, dist (x (N + n)) z ≤ K * q ^ n) ∧
    (θ ∈ Ioo (1 / 2) 1 → ∃ K > (0 : ℝ), ∃ N,
      ∀ n, dist (x (N + n)) z ≤ K * ((n : ℝ) + 1) ^ (-((1 - θ) / (2 * θ - 1)))) := by
  obtain ⟨D, hD, Nd, hdist⟩ := power_distance_bound_of_kl ha hb hA hθ hE hlim hdec herr hx hkl
  obtain ⟨hzero, hgeom, hpoly⟩ :=
    kurdykaLojasiewicz_objective_rate_trichotomy ha hb hA hθ hE hlim hdec herr hkl
  let α : ℝ := min (1 / 2 : ℝ) (1 - θ)
  have hα : 0 < α := lt_min (by norm_num) (sub_pos.mpr hθ.2)
  have hanti : Antitone E := antitone_nat_of_succ_le fun n ↦
    sub_nonneg.mp ((mul_nonneg ha.le (sq_nonneg _)).trans (hdec n))
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    obtain ⟨N, hN⟩ := hzero hz
    refine ⟨max N Nd, fun n ↦ ?_⟩
    have he : E (max N Nd + n) = 0 := by
      apply le_antisymm ?_ (hE _)
      have hh := hanti ((le_max_left N Nd).trans (Nat.le_add_right (max N Nd) n))
      simpa only [show E N = 0 by simpa only [Nat.add_zero] using hN 0] using hh
    have hd := hdist (max N Nd + n)
      ((le_max_right N Nd).trans (Nat.le_add_right (max N Nd) n))
    change dist (x (max N Nd + n)) z ≤ D * E (max N Nd + n) ^ α at hd
    rw [he, Real.zero_rpow hα.ne', mul_zero] at hd
    exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)
  · intro hreg
    obtain ⟨q, hq, K, hK, N, hN⟩ := hgeom hreg
    refine ⟨q ^ α, ⟨Real.rpow_pos_of_pos hq.1 _, Real.rpow_lt_one hq.1.le hq.2 hα⟩,
      D * K ^ α, mul_pos hD (Real.rpow_pos_of_pos hK _), max N Nd, fun n ↦ ?_⟩
    calc dist (x (max N Nd + n)) z ≤ D * E (max N Nd + n) ^ α :=
        hdist _ ((le_max_right N Nd).trans (Nat.le_add_right (max N Nd) n))
      _ ≤ D * E (N + n) ^ α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hE _) (hanti (Nat.add_le_add_right (le_max_left N Nd) n)) hα.le) hD.le
      _ ≤ D * (K * q ^ n) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hE _) (hN n) hα.le) hD.le
      _ = (D * K ^ α) * (q ^ α) ^ n := by
        rw [Real.mul_rpow hK.le (pow_nonneg hq.1.le n), ← Real.rpow_pow_comm hq.1.le α n]
        ring
  · intro hreg
    obtain ⟨K, hK, N, hN⟩ := hpoly hreg
    have hαeq : α = 1 - θ := min_eq_right (by linarith [hreg.1])
    refine ⟨D * K ^ α, mul_pos hD (Real.rpow_pos_of_pos hK _), max N Nd, fun n ↦ ?_⟩
    calc dist (x (max N Nd + n)) z ≤ D * E (max N Nd + n) ^ α :=
        hdist _ ((le_max_right N Nd).trans (Nat.le_add_right (max N Nd) n))
      _ ≤ D * E (N + n) ^ α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hE _) (hanti (Nat.add_le_add_right (le_max_left N Nd) n)) hα.le) hD.le
      _ ≤ D * (K * ((n : ℝ) + 1) ^ (-(1 / (2 * θ - 1)))) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hE _) (hN n) hα.le) hD.le
      _ = (D * K ^ α) * ((n : ℝ) + 1) ^ (-((1 - θ) / (2 * θ - 1))) := by
        rw [Real.mul_rpow hK.le (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity)]
        have he : -(1 / (2 * θ - 1)) * α = -((1 - θ) / (2 * θ - 1)) := by rw [hαeq]; ring
        rw [he]
        ring

end Metric

section Intrinsic

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Constructed critical limit with KL exponent rates.** Pointwise power KL properties
with one exponent on an attracting nonempty compact constant finite level set, sufficient
decrease, and actual new-iterate relative-error subgradients construct a critical limit
and the full finite/geometric/polynomial distance-rate trichotomy.
This differs from [paperlib2026p] by constructing the limit through compact local KL,
retaining the standard preceding-step relative error and both infinite-value guards, and
allowing arbitrary real normed spaces without completeness or finite dimensionality. -/
@[main_result, cite paperlib2026p (relation := adapted),
  convergence (problem := kurdykaLojasiewicz) (algorithm := sufficientDecrease)
    (mode := lastIterate) (rate := "Constructed critical limit with KL exponent trichotomy")]
theorem subdiffKL_critical_rate_trichotomy_of_local_compact
    {φ : H → EReal} {C : Set H} {c a b θ : ℝ} {x : ℕ → H} {ξ : ℕ → H →L[ℝ] ℝ}
    (hC : IsCompact C) (hne : C.Nonempty) (hconst : ∀ z ∈ C, φ z = (c : EReal))
    (hθ : θ ∈ Ico 0 1)
    (hpower : ∀ z ∈ C, ∃ U ∈ 𝓝 z, ∃ η A, 0 < A ∧
      SatisfiesSubdiffKLOn φ U c η (lojasiewiczProfile A θ))
    (ha : 0 < a) (hb : 0 < b) (hmem : ∀ n, ξ n ∈ limitingSubdiff φ (x n))
    (hdec : ∀ n, a * dist (x n) (x (n + 1)) ^ 2 ≤
      (φ (x n)).toReal - (φ (x (n + 1))).toReal)
    (herr : ∀ n, ‖ξ (n + 1)‖ ≤ b * dist (x n) (x (n + 1)))
    (hdist : Tendsto (fun n ↦ Metric.infDist (x n) C) atTop (𝓝 0))
    (henergy : Tendsto (fun n ↦ (φ (x n)).toReal) atTop (𝓝 c)) :
    Summable (fun n ↦ dist (x n) (x (n + 1))) ∧
      ∃ z ∈ C, Tendsto x atTop (𝓝 z) ∧ (0 : H →L[ℝ] ℝ) ∈ limitingSubdiff φ z ∧
        (θ = 0 → ∃ N, ∀ n, x (N + n) = z) ∧
        (θ ∈ Ioc 0 (1 / 2) → ∃ q ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ N,
          ∀ n, dist (x (N + n)) z ≤ K * q ^ n) ∧
        (θ ∈ Ioo (1 / 2) 1 → ∃ K > (0 : ℝ), ∃ N,
          ∀ n, dist (x (N + n)) z ≤ K * ((n : ℝ) + 1) ^ (-((1 - θ) / (2 * θ - 1)))) := by
  have hlocal : ∀ z ∈ C, HasLocalSubdiffKLAt φ z := by
    intro z hz
    obtain ⟨U, hU, η, A, _, hkl⟩ := hpower z hz
    refine ⟨?_, ?_, U, hU, η, lojasiewiczProfile A θ, ?_⟩
    · rw [hconst z hz]
      exact EReal.coe_ne_bot c
    · rw [hconst z hz]
      exact EReal.coe_ne_top c
    · simpa only [hconst z hz, EReal.toReal_coe] using hkl
  obtain ⟨hsum, z, hz, hx, hcrit⟩ := subdiffKL_critical_convergence_of_local_compact
    hC hne hconst hlocal ha hb hmem hdec herr hdist henergy
  obtain ⟨U, hU, η, A, hA, hKL⟩ := hpower z hz
  let E : ℕ → ℝ := fun n ↦ (φ (x n)).toReal - c
  have hanti : Antitone (fun n ↦ (φ (x n)).toReal) := antitone_nat_of_succ_le fun n ↦
    sub_nonneg.mp ((mul_nonneg ha.le (sq_nonneg _)).trans (hdec n))
  have hE : ∀ n, 0 ≤ E n := fun n ↦ sub_nonneg.mpr (le_of_tendsto henergy
    ((eventually_ge_atTop n).mono fun _ hk ↦ hanti hk))
  have hElim : Tendsto E atTop (𝓝 0) := by simpa only [sub_self] using henergy.sub_const c
  have hdecE : ∀ n, a * dist (x n) (x (n + 1)) ^ 2 ≤ E n - E (n + 1) := by
    intro n
    simpa only [E, sub_sub_sub_cancel_right] using hdec n
  have htail : ∀ᶠ n in atTop, E (n + 1) < η ∧
      (0 < E (n + 1) →
        1 ≤ deriv (lojasiewiczProfile A θ) (E (n + 1)) * ‖ξ (n + 1)‖) := by
    have hnear := (hx.comp (tendsto_add_atTop_nat 1)).eventually hU
    have hval := (henergy.comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_lt_nhds (lt_add_of_pos_right c hKL.1.eta_pos))
    filter_upwards [hnear, hval] with n hn hv
    change x (n + 1) ∈ U at hn
    change (φ (x (n + 1))).toReal < c + η at hv
    refine ⟨by dsimp [E]; linarith, fun hp ↦ ?_⟩
    exact hKL.2 (x (n + 1)) hn (hmem _).1 (hmem _).2.1
      ⟨by dsimp [E] at hp; linarith, hv⟩ (ξ (n + 1)) (hmem _)
  exact ⟨hsum, z, hz, hx, hcrit,
    kurdykaLojasiewicz_rate_trichotomy (slope := fun n ↦ ‖ξ n‖)
      ha hb hA hθ hE hElim hdecE herr hx htail⟩

end Intrinsic

end OptimizationDynamics
