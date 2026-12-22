/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.StochasticApproximation.Interpolation
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import OptimizationDynamics.Foundations.Probability.Martingale.Convergence
import OptimizationDynamics.Meta.Provenance

/-!
# Stochastic approximation with a set-valued drift

Each sampled update uses a selected graph value of the drift. The affine
interpolation is a perturbed solution of the negative-drift inclusion when
scaled drifts vanish and accumulated noise converges.
-/

@[expose] public section

open Set Filter Finset Topology MeasureTheory

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Graph enlargement in the differential-inclusion method of [benaim2005].
The perturbation can move both the query point and its selected velocity. -/
def driftEnlargement (A : E → Set E) (δ : ℝ) (x : E) : Set E :=
  {v | ∃ y w, dist x y < δ ∧ w ∈ A y ∧ dist v w < δ}

/-- An affine iterate path and the primitive of the signed oracle errors,
with a selected drift value at each iterate. -/
structure IsSelectedDriftInterpolation (η : ℕ → ℝ) (a ξ u : ℕ → E) (x w : ℝ → E) : Prop where
  position : ∀ n t, t ∈ Icc (stochasticApproximationTime η n)
      (stochasticApproximationTime η (n + 1)) →
    x t = u n - (t - stochasticApproximationTime η n) • (a n + ξ n)
  noise : ∀ n t, t ∈ Icc (stochasticApproximationTime η n)
      (stochasticApproximationTime η (n + 1)) →
    w t = (∑ j ∈ range n, η j • ξ j) + (t - stochasticApproximationTime η n) • ξ n

/-- The single-valued Robbins–Monro interpolation uses selections `F (u n)`. -/
theorem IsStochasticApproximationInterpolation.toIsSelectedDriftInterpolation
    {F : E → E} {η : ℕ → ℝ} {ξ u : ℕ → E} {x w : ℝ → E}
    (h : IsStochasticApproximationInterpolation F η ξ u x w) :
    IsSelectedDriftInterpolation η (fun n ↦ F (u n)) ξ u x w :=
  ⟨h.position, h.noise⟩

/-- A perturbed solution of `x' ∈ -A(x)` written using the absolutely
continuous primitive `w` of the signed noise. The increment condition is
the vanishing integral of the noise over bounded forward time windows. -/
structure IsDifferentialInclusionPerturbedSolution (A : E → Set E)
    (x w : ℝ → E) : Prop where
  absolutelyContinuous : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t →
    AbsolutelyContinuousOnInterval x s t ∧ AbsolutelyContinuousOnInterval w s t
  velocity : ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ᵐ t : ℝ ∂volume.restrict (Ici 0), ∃ d e : E,
      HasDerivAt x d t ∧ HasDerivAt w e t ∧ -(d + e) ∈ driftEnlargement A (δ t) (x t)
  noise : ∀ T ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ s ∈ Icc t (t + T), ‖w s - w t‖ ≤ ε

private theorem monotone_time {η : ℕ → ℝ} (hη : ∀ n, 0 ≤ η n) :
    Monotone (stochasticApproximationTime η) :=
  monotone_nat_of_le_succ (fun n ↦ by
    rw [stochasticApproximationTime_succ]
    exact le_add_of_nonneg_right (hη n))

private theorem absolutelyContinuousOnInterval_of_affine_timeCells
    {η : ℕ → ℝ} {g : ℝ → E} (hη : ∀ n, 0 ≤ η n)
    (hinf : Tendsto (stochasticApproximationTime η) atTop atTop)
    (b v : ℕ → E) (hg : ∀ n t, t ∈ Icc (stochasticApproximationTime η n)
      (stochasticApproximationTime η (n + 1)) →
      g t = b n + (t - stochasticApproximationTime η n) • v n)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : AbsolutelyContinuousOnInterval g s t := by
  let θ := stochasticApproximationTime η
  have hmono := monotone_time hη
  have h0 : θ 0 = 0 := by simp [θ, stochasticApproximationTime]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hinf.eventually (eventually_ge_atTop (max s t)))
  have hLip (n : ℕ) : ∃ K : NNReal, LipschitzOnWith K g (Icc 0 (θ n)) := by
    induction n with
    | zero =>
      rw [h0, Set.Icc_self]
      refine ⟨0, LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp hp, Set.mem_singleton_iff.mp hq, dist_self]
      simp
    | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      let C := K + ‖v n‖₊
      have hleft := hK.weaken (show K ≤ C from le_add_of_nonneg_right (by positivity))
      have hright : LipschitzOnWith C g (Icc (θ n) (θ (n + 1))) := by
        apply LipschitzOnWith.of_dist_le_mul
        intro a ha b hb
        rw [dist_eq_norm, hg n a ha, hg n b hb, add_sub_add_left_eq_sub, ← sub_smul,
          sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, Real.dist_eq, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show ‖v n‖₊ ≤ C from le_add_of_nonneg_left (by positivity)))
          (abs_nonneg _)
      refine ⟨C, LipschitzOnWith.of_dist_le_mul (fun a ha b hb ↦ ?_)⟩
      suffices h : ∀ {p q : ℝ}, p ∈ Icc 0 (θ (n + 1)) → q ∈ Icc 0 (θ (n + 1)) → p ≤ q →
          dist (g p) (g q) ≤ (C : ℝ) * dist p q by
        rcases le_total a b with hab | hba
        · exact h ha hb hab
        · simpa only [dist_comm] using h hb ha hba
      intro p q hp hq hpq
      by_cases hq' : q ≤ θ n
      · exact hleft.dist_le_mul p ⟨hp.1, hpq.trans hq'⟩ q ⟨hq.1, hq'⟩
      by_cases hp' : θ n ≤ p
      · exact hright.dist_le_mul p ⟨hp', hp.2⟩ q ⟨hp'.trans hpq, hq.2⟩
      have hn : 0 ≤ θ n := by rw [← h0]; exact hmono (Nat.zero_le _)
      have hd : dist p (θ n) + dist (θ n) q = dist p q := by
        simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hp')),
          abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hq')), abs_of_nonpos (sub_nonpos.mpr hpq)]
        ring
      exact (dist_triangle _ (g (θ n)) _).trans (by
        rw [← hd, mul_add]
        exact add_le_add (hleft.dist_le_mul p ⟨hp.1, le_of_not_ge hp'⟩ (θ n) ⟨hn, le_rfl⟩)
          (hright.dist_le_mul (θ n) ⟨le_rfl, hmono (Nat.le_succ n)⟩ q ⟨le_of_not_ge hq', hq.2⟩))
  obtain ⟨K, hK⟩ := hLip N
  exact (hK.mono (Icc_subset_Icc (le_min hs ht) (hN N le_rfl))).absolutelyContinuousOnInterval

variable {A : E → Set E} {η : ℕ → ℝ} {a ξ u : ℕ → E} {x w : ℝ → E}

/-- Affine interpolants of stochastic approximation with set-valued drift
are perturbed solutions under vanishing scaled drifts and convergent noise.
This specializes [benaim2005], Section 1, to convergence of the entire
noise series, with arbitrary selections of the set-valued field. -/
@[main_result, cite benaim2005 "Section 1, interpolated processes as perturbed solutions"
  (relation := specializes)]
theorem IsSelectedDriftInterpolation.isDifferentialInclusionPerturbedSolution
    (h : IsSelectedDriftInterpolation η a ξ u x w) (hη : ∀ n, 0 ≤ η n)
    (hinf : Tendsto (stochasticApproximationTime η) atTop atTop)
    (hA : ∀ n, a n ∈ A (u n)) (ha : Tendsto (fun n ↦ η n • a n) atTop (𝓝 0))
    {W : E} (hW : Tendsto (fun n ↦ ∑ j ∈ range n, η j • ξ j) atTop (𝓝 W)) :
    IsDifferentialInclusionPerturbedSolution A x w := by
  classical
  let θ := stochasticApproximationTime η
  let B (n : ℕ) := ∑ j ∈ range n, η j • ξ j
  let idx (t : ℝ) := if ht : 0 ≤ t then
    (IsStochasticApproximationInterpolation.exists_mem_timeCell hinf ht).choose else 0
  have hi {t : ℝ} (ht : 0 ≤ t) : t ∈ Ico (θ (idx t)) (θ (idx t + 1)) := by
    simpa only [idx, dite_eq_left ht] using
      (IsStochasticApproximationInterpolation.exists_mem_timeCell hinf ht).choose_spec
  have hIdx : Tendsto idx atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop (θ N), eventually_ge_atTop (0 : ℝ)] with t ht ht0
    by_contra! hlt
    exact (not_lt_of_ge ((monotone_time hη (Nat.succ_le_of_lt hlt)).trans ht)) (hi ht0).2
  have hξ : Tendsto (fun n ↦ η n • ξ n) atTop (𝓝 0) := by
    simpa only [B, Function.comp_def, sum_range_succ, add_sub_cancel_left, sub_self] using
      (hW.comp (tendsto_add_atTop_nat 1)).sub hW
  have hθ (n : ℕ) {t : ℝ} (ht : t ∈ Icc (θ n) (θ (n + 1))) :
      0 ≤ t - θ n ∧ t - θ n ≤ η n := by
    have hh := ht.2
    rw [show θ (n + 1) = θ n + η n from stochasticApproximationTime_succ η n] at hh
    exact ⟨sub_nonneg.mpr ht.1, by linarith only [hh]⟩
  let lag (n : ℕ) := ‖η n • a n‖ + ‖η n • ξ n‖ + 1 / ((n : ℝ) + 1)
  have hLag : Tendsto lag atTop (𝓝 0) := by
    simpa only [lag, norm_zero, add_zero] using
      (ha.norm.add hξ.norm).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hWL : Tendsto w atTop (𝓝 W) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hB := ((tendsto_iff_dist_tendsto_zero.mp hW).comp hIdx)
    have hErr := (hξ.norm.comp hIdx)
    have hlim : Tendsto (fun t ↦ ‖η (idx t) • ξ (idx t)‖ + dist (B (idx t)) W) atTop (𝓝 0) := by
      simpa only [norm_zero, add_zero, B, Function.comp_def] using hErr.add hB
    refine squeeze_zero' (Eventually.of_forall (fun _ ↦ dist_nonneg)) ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    let n := idx t
    have hc := Ico_subset_Icc_self (hi ht)
    have hd : dist (w t) (B n) ≤ ‖η n • ξ n‖ := by
      rw [dist_eq_norm, h.noise n t hc, show ∑ j ∈ range n, η j • ξ j = B n from rfl,
        add_sub_cancel_left, norm_smul, norm_smul, Real.norm_of_nonneg (hθ n hc).1,
        Real.norm_of_nonneg (hη n)]
      exact mul_le_mul_of_nonneg_right (hθ n hc).2 (norm_nonneg _)
    exact (dist_triangle _ (B n) _).trans (add_le_add_left hd _)
  refine ⟨fun s t hs ht ↦ ⟨?_, ?_⟩, ⟨lag ∘ idx, hLag.comp hIdx, ?_⟩, ?_⟩
  · exact absolutelyContinuousOnInterval_of_affine_timeCells hη hinf u (fun n ↦ -(a n + ξ n))
      (fun n t ht ↦ by rw [h.position n t ht, smul_neg, sub_eq_add_neg]) hs ht
  · exact absolutelyContinuousOnInterval_of_affine_timeCells hη hinf B ξ h.noise hs ht
  · have hGrid : ∀ᵐ t : ℝ ∂volume.restrict (Ici 0), t ∉ range θ := by
      rw [ae_iff]
      have hzero := (countable_range θ).measure_zero volume
      have hle := (Measure.restrict_le_self (s := Ici (0 : ℝ)) (μ := volume)) (range θ)
      rw [hzero] at hle
      simpa only [not_not, Set.ofPred_mem_eq] using nonpos_iff_eq_zero.mp hle
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici, hGrid] with t ht htGrid
    let n := idx t
    have hc := hi ht
    have hInt : t ∈ Ioo (θ n) (θ (n + 1)) :=
      ⟨lt_of_le_of_ne hc.1 (fun he ↦ htGrid ⟨n, he⟩), hc.2⟩
    have hp : HasDerivAt x (-(a n + ξ n)) t := by
      have hd := (((hasDerivAt_id' t).sub_const (θ n)).smul_const (-(a n + ξ n))).const_add (u n)
      simp only [one_smul] at hd
      apply hd.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hInt.1 hInt.2] with s hs
      rw [h.position n s (Ioo_subset_Icc_self hs), smul_neg, sub_eq_add_neg]
    have hw : HasDerivAt w (ξ n) t := by
      have hd := (((hasDerivAt_id' t).sub_const (θ n)).smul_const (ξ n)).const_add (B n)
      simp only [one_smul] at hd
      apply hd.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hInt.1 hInt.2] with s hs
      exact h.noise n s (Ioo_subset_Icc_self hs)
    have hd : dist (x t) (u n) ≤ ‖η n • a n‖ + ‖η n • ξ n‖ := by
      rw [dist_eq_norm, h.position n t (Ico_subset_Icc_self hc), sub_right_comm,
        sub_self, zero_sub, norm_neg, norm_smul,
        Real.norm_of_nonneg (hθ n (Ico_subset_Icc_self hc)).1]
      calc
        _ ≤ η n * ‖a n + ξ n‖ :=
          mul_le_mul_of_nonneg_right (hθ n (Ico_subset_Icc_self hc)).2 (norm_nonneg _)
        _ ≤ _ := by
          simpa only [norm_smul, Real.norm_of_nonneg (hη n), mul_add] using
            mul_le_mul_of_nonneg_left (norm_add_le (a n) (ξ n)) (hη n)
    refine ⟨_, _, hp, hw, u n, a n, ?_, hA n, ?_⟩
    · exact hd.trans_lt (lt_add_of_pos_right _ (by positivity))
    · have he : -( -(a n + ξ n) + ξ n) = a n := by abel
      rw [he, dist_self]
      change 0 < lag n
      dsimp only [lag]
      positivity
  · intro T ε hε
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp
      ((tendsto_iff_dist_tendsto_zero.mp hWL).eventually_lt_const (show 0 < ε / 2 by positivity))
    filter_upwards [eventually_ge_atTop t₀] with t ht s hs
    rw [← dist_eq_norm]
    have hs' := ht₀ s (ht.trans hs.1)
    have ht' := ht₀ t ht
    have htri := dist_triangle (w s) W (w t)
    rw [dist_comm W] at htri
    linarith only [htri, hs', ht']

/-- Coordinate martingale differences with summable scaled second moments
give almost-sure perturbed solutions in a finite-dimensional coordinate space.
This specializes the martingale-noise criterion in [benaim2005], Section 1. -/
@[main_result, cite benaim2005 "Section 1, perturbed solutions under martingale noise"
  (relation := specializes)]
theorem stochasticApproximation_isPerturbedSolution_ae
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) {A : (I → ℝ) → Set (I → ℝ)}
    {η : ℕ → ℝ} {a ξ u : Ω → ℕ → I → ℝ} {x w : Ω → ℝ → I → ℝ}
    (hη : ∀ n, 0 ≤ η n) (hinf : Tendsto (stochasticApproximationTime η) atTop atTop)
    (h : ∀ᵐ ω ∂μ, IsSelectedDriftInterpolation η (a ω) (ξ ω) (u ω) (x ω) (w ω) ∧
      (∀ n, a ω n ∈ A (u ω n)) ∧ Tendsto (fun n ↦ η n • a ω n) atTop (𝓝 0))
    (hd : ∀ i n, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ η n * ξ ω n i))
    (hd2 : ∀ i n, MemLp (fun ω ↦ η n * ξ ω n i) 2 μ)
    (hc : ∀ i n, μ[fun ω ↦ η n * ξ ω n i | ℱ n] =ᵐ[μ] 0)
    (hsum : ∀ i, Summable (fun n ↦ ∫ ω, (η n * ξ ω n i) ^ 2 ∂μ)) :
    ∀ᵐ ω ∂μ, IsDifferentialInclusionPerturbedSolution A (x ω) (w ω) := by
  classical
  have hNoise (i : I) : ∀ᵐ ω ∂μ, ∃ l : ℝ,
      Tendsto (fun n ↦ ∑ j ∈ range n, η j * ξ ω j i) atTop (𝓝 l) :=
    ae_tendsto_sum_range_of_summable_integral_sq (ℱ := ℱ) (hd i) (hd2 i) (hc i) (hsum i)
  filter_upwards [h, ae_all_iff.mpr hNoise] with ω ⟨hω, hA, ha⟩ hξ
  choose W hW using hξ
  apply hω.isDifferentialInclusionPerturbedSolution hη hinf hA ha (W := W)
  apply tendsto_pi_nhds.mpr
  intro i
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hW i

@[deprecated (since := "2026-12-13")]
alias ae_isDifferentialInclusionPerturbedSolution_of_summable_integral_sq :=
  stochasticApproximation_isPerturbedSolution_ae

end OptimizationDynamics
