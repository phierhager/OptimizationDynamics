/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
import OptimizationDynamics.Operator.SmoothGradient
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Spectrum
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import OptimizationDynamics.Convergence.Nonconvex.StrictSaddleAndPGD

/-!
# Perturbed Gradient Descent: Probabilistic Ball-Perturbation Coupling and High-Probability
Complexity

This module completes Section 6 item `6.20` (`[jin2017]`) from `Partial` to full probabilistic
guarantees linking `pgd_two_point_coupling_escape`, `pgd_ball_stuck_measure_le`, and
`pgd_second_order_complexity`:

* `pgd_iterate_descent_from_displacement`: displacement-squared energy drop along deterministic GD
  trajectories (`‖gd^[t] z - z‖² ≤ 2 η t (f z - f (gd^[t] z))`).
* `pgd_epoch_escape_prob`: for uniform perturbations `ξ ~ Uniform(closedBall 0 r)` around an
  approximate stationary point with negative curvature `< -√(ρ ε)`, the stuck region has
  probability at most `√(finrank ℝ E + 1) * δ₀ / r`, and escaping trajectories achieve
  `f (gd^[T] (xTilde + ξ)) ≤ f xTilde - Δ_esc`.
* `pgd_second_order_complexity_whp`: for the actual multi-epoch stochastic PGD process on the
  product probability space `(Fin M → E, ∏ Uniform(closedBall 0 r))`, an `(ε, √(ρ ε))`-second-order
  stationary point is visited within `M` epochs (at most `M * max 1 T` total steps) with
  probability at least `1 - δ`.
-/

@[expose] public section

open Filter Set Topology MeasureTheory
open scoped InnerProductSpace BigOperators

namespace OptimizationDynamics

section PerturbedGDPAC

private lemma smooth_descent_ineq_pgd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hLip : LipschitzWith (Real.toNNReal L) g) (x d : E) :
    f (x + d) ≤ f x + ⟪g x, d⟫_ℝ + (L / 2) * ‖d‖ ^ 2 := by
  have hF : ∀ z ∈ (univ : Set E), HasFDerivAt f (innerSL ℝ (g z)) z := fun z _ ↦ hf z
  have hLF : LipschitzOnWith (Real.toNNReal L) (fun z ↦ innerSL ℝ (g z)) univ := by
    intro u _ v _
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL, ← map_sub]
    have hnorm : ‖innerSL ℝ (g u - g v)‖ ≤ ‖g u - g v‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
        rw [innerSL_apply_apply, Real.norm_eq_abs]
        exact abs_real_inner_le_norm _ _
    have hguv : ‖g u - g v‖ ≤ L * ‖u - v‖ := by
      have h1 := hLip.dist_le_mul u v
      rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL] at h1
    exact hnorm.trans hguv
  have hdesc := descentLemma_fderiv convex_univ (mem_univ x) (mem_univ (x + d)) hF hLF
  simp only [innerSL_apply_apply, add_sub_cancel_left] at hdesc
  rw [Real.coe_toNNReal L hL] at hdesc
  linarith

/-- Monotone energy decrease and displacement-squared energy drop along deterministic gradient
descent iterates `gd z = z - η • g z`. -/
private theorem pgd_iterate_descent_from_displacement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} {L η : ℝ}
    (hL : 0 < L) (hη : 0 < η) (hη_le : η * L ≤ 1)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hLip : LipschitzWith (Real.toNNReal L) g)
    (z : E) :
    let gd : E → E := fun u ↦ u - η • g u
    (∀ s t : ℕ, s ≤ t → f (gd^[t] z) ≤ f (gd^[s] z)) ∧
      ∀ t : ℕ, ‖gd^[t] z - z‖ ^ 2 ≤ 2 * η * (t : ℝ) * (f z - f (gd^[t] z)) := by
  intro gd
  have hstep_dec : ∀ u : E, f (gd u) ≤ f u - (1 / (2 * η)) * ‖gd u - u‖ ^ 2 := by
    intro u
    have h1 := pgd_large_gradient_descent hL hη hη_le hf hLip u
    have hdiff : gd u - u = -(η • g u) := by
      dsimp only [gd]
      abel
    have hnorm : ‖gd u - u‖ ^ 2 = η ^ 2 * ‖g u‖ ^ 2 := by
      rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hη.le, mul_pow]
    have hcoef : (1 / (2 * η)) * ‖gd u - u‖ ^ 2 = (η / 2) * ‖g u‖ ^ 2 := by
      rw [hnorm]
      field_simp [hη.ne']
    linarith
  have hant : ∀ s t : ℕ, s ≤ t → f (gd^[t] z) ≤ f (gd^[s] z) := by
    intro s t hst
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : s ≤ s + k := Nat.le_add_right s k
      have h1 := hstep_dec (gd^[s + k] z)
      have h2 : 0 ≤ (1 / (2 * η)) * ‖gd (gd^[s + k] z) - gd^[s + k] z‖ ^ 2 := by positivity
      have h3 : f (gd^[s + (k + 1)] z) = f (gd (gd^[s + k] z)) := by
        rw [← add_assoc, Function.iterate_succ_apply']
      linarith [ih hk]
  refine ⟨hant, fun t ↦ ?_⟩
  have hsum_sq : ∑ j ∈ Finset.range t, ‖gd^[j + 1] z - gd^[j] z‖ ^ 2 ≤
      2 * η * (f z - f (gd^[t] z)) := by
    induction t with
    | zero => simp
    | succ k ih =>
      have h1 := hstep_dec (gd^[k] z)
      have hnext : gd^[k + 1] z = gd (gd^[k] z) := Function.iterate_succ_apply' gd k z
      rw [← hnext] at h1
      have hmul : ‖gd^[k + 1] z - gd^[k] z‖ ^ 2 ≤ 2 * η * (f (gd^[k] z) - f (gd^[k + 1] z)) := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * η)
        have heq : 2 * η * (1 / (2 * η) * ‖gd^[k + 1] z - gd^[k] z‖ ^ 2) =
            ‖gd^[k + 1] z - gd^[k] z‖ ^ 2 := by
          field_simp [hη.ne']
        linarith
      calc ∑ j ∈ Finset.range (k + 1), ‖gd^[j + 1] z - gd^[j] z‖ ^ 2
          = (∑ j ∈ Finset.range k, ‖gd^[j + 1] z - gd^[j] z‖ ^ 2) +
              ‖gd^[k + 1] z - gd^[k] z‖ ^ 2 := Finset.sum_range_succ _ k
        _ ≤ 2 * η * (f z - f (gd^[k] z)) + 2 * η * (f (gd^[k] z) - f (gd^[k + 1] z)) :=
            add_le_add ih hmul
        _ = 2 * η * (f z - f (gd^[k + 1] z)) := by ring
  have hdisp : ‖gd^[t] z - z‖ ≤ ∑ j ∈ Finset.range t, ‖gd^[j + 1] z - gd^[j] z‖ := by
    have htel : ∀ m : ℕ, gd^[m] z - z = ∑ j ∈ Finset.range m, (gd^[j + 1] z - gd^[j] z) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]
        abel
    rw [htel t]
    exact norm_sum_le _ _
  have hcs : (∑ j ∈ Finset.range t, ‖gd^[j + 1] z - gd^[j] z‖) ^ 2 ≤
      (t : ℝ) * ∑ j ∈ Finset.range t, ‖gd^[j + 1] z - gd^[j] z‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t)
      (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖gd^[j + 1] z - gd^[j] z‖)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] using h
  calc ‖gd^[t] z - z‖ ^ 2
      ≤ (∑ j ∈ Finset.range t, ‖gd^[j + 1] z - gd^[j] z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdisp 2
    _ ≤ (t : ℝ) * ∑ j ∈ Finset.range t, ‖gd^[j + 1] z - gd^[j] z‖ ^ 2 := hcs
    _ ≤ (t : ℝ) * (2 * η * (f z - f (gd^[t] z))) :=
        mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg t)
    _ = 2 * η * (t : ℝ) * (f z - f (gd^[t] z)) := by ring

/-- If a trajectory initialized inside `closedBall xTilde r` escapes `closedBall xTilde S` within
`T` gradient-descent steps, then the `T`-step iterate drops `f` below `f xTilde - Δ_esc`. -/
private theorem pgd_escape_implies_energy_drop
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} {xTilde z : E} {L η r S Δ_esc : ℝ} {T t : ℕ}
    (hL : 0 < L) (hη : 0 < η) (hη_le : η * L ≤ 1) (_hr : 0 ≤ r) (hrS : r ≤ S)
    (hT : 1 ≤ T) (ht : t ≤ T)
    (hf : ∀ u, HasFDerivAt f (innerSL ℝ (g u)) u)
    (hLip : LipschitzWith (Real.toNNReal L) g)
    (hz : z ∈ Metric.closedBall xTilde r)
    (hesc : S < ‖(fun u ↦ u - η • g u)^[t] z - xTilde‖)
    (hΔ : ‖g xTilde‖ * r + (L / 2) * r ^ 2 + Δ_esc ≤ (S - r) ^ 2 / (2 * η * (T : ℝ))) :
    f ((fun u ↦ u - η • g u)^[T] z) ≤ f xTilde - Δ_esc := by
  let gd : E → E := fun u ↦ u - η • g u
  obtain ⟨hant, hdisp⟩ := pgd_iterate_descent_from_displacement hL hη hη_le hf hLip z
  have hf_T : f (gd^[T] z) ≤ f (gd^[t] z) := hant t T ht
  have hz_norm : ‖z - xTilde‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hdiff_ge : S - r ≤ ‖gd^[t] z - z‖ := by
    have htri : ‖gd^[t] z - xTilde‖ ≤ ‖gd^[t] z - z‖ + ‖z - xTilde‖ := by
      have heq : gd^[t] z - xTilde = (gd^[t] z - z) + (z - xTilde) := by abel
      rw [heq]
      exact norm_add_le _ _
    linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have h2ηT_pos : 0 < 2 * η * (T : ℝ) := by positivity
  have ht_pos : 1 ≤ t := by
    by_contra ht0
    have h0 : t = 0 := Nat.eq_zero_of_not_pos (by omega)
    rw [h0, Function.iterate_zero_apply] at hesc
    linarith
  have hfz : f z ≤ f xTilde + ‖g xTilde‖ * r + (L / 2) * r ^ 2 := by
    have h1 := smooth_descent_ineq_pgd hL.le hf hLip xTilde (z - xTilde)
    rw [add_sub_cancel] at h1
    have h2 : ⟪g xTilde, z - xTilde⟫_ℝ ≤ ‖g xTilde‖ * r :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _))
    have h3 : (L / 2) * ‖z - xTilde‖ ^ 2 ≤ (L / 2) * r ^ 2 := by gcongr
    linarith
  have hdrop_t : (S - r) ^ 2 / (2 * η * (T : ℝ)) ≤ f z - f (gd^[t] z) := by
    have hsq1 : (S - r) ^ 2 ≤ ‖gd^[t] z - z‖ ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hrS) hdiff_ge 2
    have hsq2 : ‖gd^[t] z - z‖ ^ 2 ≤ 2 * η * (t : ℝ) * (f z - f (gd^[t] z)) := hdisp t
    have hfz_ge : 0 ≤ f z - f (gd^[t] z) := sub_nonneg.mpr (hant 0 t (Nat.zero_le t))
    have ht_le_T : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht
    have hsq3 : 2 * η * (t : ℝ) * (f z - f (gd^[t] z)) ≤
        2 * η * (T : ℝ) * (f z - f (gd^[t] z)) := by
      gcongr
    exact (div_le_iff₀' h2ηT_pos).mpr (hsq1.trans (hsq2.trans hsq3))
  linarith

section FiniteDimPGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- From a negative curvature witness `⟪A z, z⟫ < -γ₀ ‖z‖²` for a symmetric operator `A`,
extract a unit eigenvector `e₁` with minimum eigenvalue `-γ < -γ₀` (`γ > γ₀`). -/
private theorem exists_min_neg_eigenpair {A : E →L[ℝ] E} {γ₀ : ℝ} (_hγ₀ : 0 ≤ γ₀)
    (hA_sym : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hneg : ∃ z : E, ⟪A z, z⟫_ℝ < -γ₀ * ‖z‖ ^ 2) :
    ∃ (e₁ : E) (γ : ℝ), γ₀ < γ ∧ ‖e₁‖ = 1 ∧ A e₁ = (-γ) • e₁ ∧
      ∀ z : E, (-γ) * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ := by
  obtain ⟨z₀, hz₀⟩ := hneg
  have hz₀_ne : z₀ ≠ 0 := by
    rintro rfl
    simp at hz₀
  have : Nontrivial E := ⟨⟨z₀, 0, hz₀_ne⟩⟩
  have hd_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  let d := Module.finrank ℝ E
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos
  let b : OrthonormalBasis (Fin d) ℝ E := hA_sym.eigenvectorBasis rfl
  let lam : Fin d → ℝ := hA_sym.eigenvalues rfl
  have heig (i : Fin d) : A (b i) = lam i • b i :=
    (hA_sym.hasEigenvector_eigenvectorBasis rfl i).apply_eq_smul
  have hdiag (z : E) : ⟪A z, z⟫_ℝ = ∑ i : Fin d, lam i * ⟪b i, z⟫_ℝ ^ 2 := by
    have hz_sum : ∑ i : Fin d, ⟪b i, z⟫_ℝ • b i = z := b.sum_repr' z
    have hAz : A z = ∑ i : Fin d, (lam i * ⟪b i, z⟫_ℝ) • b i := by
      conv_lhs => rw [← hz_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, heig i, smul_smul, mul_comm]
    rw [hAz, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm]
    ring
  have hnorm_sq (z : E) : ‖z‖ ^ 2 = ∑ i : Fin d, ⟪b i, z⟫_ℝ ^ 2 := by
    have hz_sum : ∑ i : Fin d, ⟪b i, z⟫_ℝ • b i = z := b.sum_repr' z
    conv_lhs => rw [← hz_sum, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, inner_sum]
    have hdelta : ∀ j : Fin d, ⟪b i, ⟪b j, z⟫_ℝ • b j⟫_ℝ =
        if j = i then ⟪b i, z⟫_ℝ else 0 := by
      intro j
      rw [real_inner_smul_right]
      by_cases hij : j = i
      · subst hij
        simp only [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one, ↓reduceIte]
      · simp only [b.orthonormal.2 (Ne.symm hij), mul_zero, hij, ↓reduceIte]
    simp only [hdelta, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ lam Finset.univ_nonempty
  refine ⟨b i₀, -lam i₀, ?_, b.orthonormal.1 i₀, ?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hge_all : ∀ i : Fin d, -γ₀ ≤ lam i :=
      fun i ↦ (by linarith : -γ₀ ≤ lam i₀).trans (hi₀_min i (Finset.mem_univ i))
    have hlb : -γ₀ * ‖z₀‖ ^ 2 ≤ ⟪A z₀, z₀⟫_ℝ := by
      rw [hdiag z₀, hnorm_sq z₀, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hge_all i) (sq_nonneg _)
    linarith
  · simp [heig i₀]
  · intro z
    rw [hdiag z, hnorm_sq z, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle : -(-lam i₀) ≤ lam i := by
      rw [neg_neg]
      exact hi₀_min i (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

variable [MeasurableSpace E] [BorelSpace E]

/-- Uniform probability measure on `Metric.closedBall (0 : E) r` induced by a Haar measure `μ`. -/
noncomputable def uniformBallMeasure (μ : Measure E) (r : ℝ) : Measure E :=
  (μ (Metric.closedBall (0 : E) r))⁻¹ • μ.restrict (Metric.closedBall (0 : E) r)

omit [BorelSpace E] in
/-- `uniformBallMeasure μ r` is a probability measure whenever `0 < r`. -/
private theorem isProbabilityMeasure_uniformBallMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (uniformBallMeasure μ r) := by
  have hpos : 0 < μ (Metric.closedBall (0 : E) r) :=
    (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hr)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hlt : μ (Metric.closedBall (0 : E) r) < ⊤ :=
    (isCompact_closedBall (0 : E) r).measure_lt_top
  refine ⟨?_⟩
  simp only [uniformBallMeasure, Measure.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact ENNReal.inv_mul_cancel hpos.ne' hlt.ne

/-- **Single-epoch ball-perturbation escape probability bound** `[jin2017]`:
at a point `xTilde` with `‖g xTilde‖ ≤ ε` and negative Hessian curvature `< -√(ρ ε)`, drawing a
uniform perturbation `ξ ~ uniformBallMeasure μ r` and running `T` deterministic gradient-descent
steps `u ↦ u - η • g u` decreases the objective by at least `Δ_esc` (`f (gd^[T] (xTilde + ξ)) ≤
f xTilde - Δ_esc`) except on a failure event of probability at most
`√(finrank ℝ E + 1) * δ₀ / r`. -/
@[main_result, cite jin2017 "Lemma 14, single-epoch uniform ball perturbation escape probability",
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := lastIterate) (rate := "Failure probability <= sqrt(d + 1) * delta_0 / r per epoch")]
theorem pgd_epoch_escape_prob
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} {g : E → E} {B : E → E →L[ℝ] E} {xTilde : E}
    {L ρ η ε r S δ₀ Δ_esc : ℝ} {T : ℕ}
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hη : 0 < η) (hη_le : η * L ≤ 1)
    (_hε : 0 ≤ ε) (hr : 0 < r) (hrS : r ≤ S) (hδ₀ : 0 < δ₀) (hT : 1 ≤ T)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hLip_g : LipschitzWith (Real.toNNReal L) g)
    (hB_deriv : ∀ z, HasFDerivAt g (B z) z)
    (hB_lip : ∀ z, ‖B z - B xTilde‖ ≤ ρ * ‖z - xTilde‖)
    (hB_norm : ‖B xTilde‖ ≤ L)
    (hgrad_le : ‖g xTilde‖ ≤ ε)
    (hneg : ∃ z : E, ⟪B xTilde z, z⟫_ℝ < -√(ρ * ε) * ‖z‖ ^ 2)
    (hsmall : 4 * (T : ℝ) * η * ρ * S ≤ 1)
    (hesc : 4 * S < (1 + η * √(ρ * ε)) ^ T * δ₀)
    (hΔ : ε * r + (L / 2) * r ^ 2 + Δ_esc ≤ (S - r) ^ 2 / (2 * η * (T : ℝ))) :
    uniformBallMeasure μ r
      {ξ : E | f xTilde - Δ_esc < f ((fun u ↦ u - η • g u)^[T] (xTilde + ξ))} ≤
      ENNReal.ofReal (√((Module.finrank ℝ E : ℝ) + 1) * δ₀ / r) := by
  have hB_sym : (B xTilde : E →ₗ[ℝ] E).IsSymmetric := by
    intro u v
    have hf' : HasFDerivAt (fun y ↦ innerSL ℝ (g y))
        ((innerSL ℝ (E := E)).comp (B xTilde)) xTilde :=
      (innerSL ℝ (E := E)).hasFDerivAt.comp xTilde (hB_deriv xTilde)
    have hsym := second_derivative_symmetric hf hf' u v
    change ⟪(B xTilde) u, v⟫_ℝ = ⟪(B xTilde) v, u⟫_ℝ at hsym
    change ⟪(B xTilde) u, v⟫_ℝ = ⟪u, (B xTilde) v⟫_ℝ
    exact hsym.trans (real_inner_comm u ((B xTilde) v))
  obtain ⟨e₁, γ, hγ_gt, he₁_norm, hB_eig, hB_min⟩ :=
    exists_min_neg_eigenpair (Real.sqrt_nonneg (ρ * ε)) hB_sym hneg
  have hγ_pos : 0 < γ := lt_of_le_of_lt (Real.sqrt_nonneg _) hγ_gt
  have hS_pos : 0 < S := lt_of_lt_of_le hr hrS
  have hesc_γ : 4 * S < (1 + η * γ) ^ T * δ₀ := by
    have h1 : 1 + η * √(ρ * ε) ≤ 1 + η * γ := by gcongr
    have h2 : (1 + η * √(ρ * ε)) ^ T ≤ (1 + η * γ) ^ T :=
      pow_le_pow_left₀ (by positivity) h1 T
    have h3 : (1 + η * √(ρ * ε)) ^ T * δ₀ ≤ (1 + η * γ) ^ T * δ₀ :=
      mul_le_mul_of_nonneg_right h2 hδ₀.le
    exact hesc.trans_le h3
  let gd : E → E := fun u ↦ u - η • g u
  have hgd_cont : Continuous gd :=
    continuous_id.sub (continuous_const.smul hLip_g.continuous)
  let K_stuck : Set E :=
    Metric.closedBall xTilde r ∩ ⋂ t ∈ Finset.range (T + 1), {z : E | ‖gd^[t] z - xTilde‖ ≤ S}
  have hK_closed : IsClosed K_stuck := by
    refine IsClosed.inter Metric.isClosed_closedBall ?_
    refine isClosed_biInter fun t _ ↦ ?_
    exact isClosed_le ((hgd_cont.iterate t).sub continuous_const).norm continuous_const
  have hK_meas : MeasurableSet K_stuck := hK_closed.measurableSet
  have hK_sub : K_stuck ⊆ Metric.closedBall xTilde r := Set.inter_subset_left
  have hK_width : ∀ u ∈ K_stuck, ∀ w ∈ K_stuck, ∀ s : ℝ, u - w = s • e₁ → |s| ≤ δ₀ := by
    intro u hu w hw s hs
    by_contra hgt
    push Not at hgt
    rcases le_total 0 s with hs_nn | hs_le
    · have hs_gt : δ₀ < s := by rwa [abs_of_nonneg hs_nn] at hgt
      have hesc_s : 4 * S < (1 + η * γ) ^ T * s := by
        have hpow_pos : 0 < (1 + η * γ) ^ T := by positivity
        nlinarith
      obtain ⟨t, ht, h_out⟩ := pgd_two_point_coupling_escape (u := fun n ↦ gd^[n] u)
        (w := fun n ↦ gd^[n] w) hρ hγ_pos (lt_trans hδ₀ hs_gt) hη hS_pos hη_le he₁_norm
        (fun n _ ↦ Function.iterate_succ_apply' gd n u)
        (fun n _ ↦ Function.iterate_succ_apply' gd n w)
        hs hB_deriv hB_lip hB_norm hB_sym hB_eig hB_min hsmall hesc_s
      have ht_mem : t ∈ Finset.range (T + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le ht)
      have hu_in : ‖gd^[t] u - xTilde‖ ≤ S := (Set.mem_iInter₂.mp hu.2) t ht_mem
      have hw_in : ‖gd^[t] w - xTilde‖ ≤ S := (Set.mem_iInter₂.mp hw.2) t ht_mem
      rcases h_out with h1 | h2 <;> linarith
    · have hs_neg_gt : δ₀ < -s := by rwa [abs_of_nonpos hs_le] at hgt
      have hw_eq : w - u = (-s) • e₁ := by
        rw [neg_smul, ← hs]
        abel
      have hesc_s : 4 * S < (1 + η * γ) ^ T * (-s) := by
        have hpow_pos : 0 < (1 + η * γ) ^ T := by positivity
        nlinarith
      obtain ⟨t, ht, h_out⟩ := pgd_two_point_coupling_escape (u := fun n ↦ gd^[n] w)
        (w := fun n ↦ gd^[n] u) hρ hγ_pos (lt_trans hδ₀ hs_neg_gt) hη hS_pos hη_le he₁_norm
        (fun n _ ↦ Function.iterate_succ_apply' gd n w)
        (fun n _ ↦ Function.iterate_succ_apply' gd n u)
        hw_eq hB_deriv hB_lip hB_norm hB_sym hB_eig hB_min hsmall hesc_s
      have ht_mem : t ∈ Finset.range (T + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le ht)
      have hu_in : ‖gd^[t] u - xTilde‖ ≤ S := (Set.mem_iInter₂.mp hu.2) t ht_mem
      have hw_in : ‖gd^[t] w - xTilde‖ ≤ S := (Set.mem_iInter₂.mp hw.2) t ht_mem
      rcases h_out with h1 | h2 <;> linarith
  have hμ_K := pgd_ball_stuck_measure_le μ hr hδ₀.le he₁_norm hK_sub hK_meas hK_width
  have hΔ_eff : ‖g xTilde‖ * r + (L / 2) * r ^ 2 + Δ_esc ≤ (S - r) ^ 2 / (2 * η * (T : ℝ)) := by
    have hmul : ‖g xTilde‖ * r ≤ ε * r := mul_le_mul_of_nonneg_right hgrad_le hr.le
    linarith
  have hbad_sub :
      Metric.closedBall (0 : E) r ∩ {ξ : E | f xTilde - Δ_esc < f (gd^[T] (xTilde + ξ))} ⊆
        (fun ξ : E ↦ xTilde + ξ) ⁻¹' K_stuck := by
    rintro ξ ⟨hξ_ball, hξ_bad⟩
    have hmem_ball : xTilde + ξ ∈ Metric.closedBall xTilde r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hξ_ball
    refine ⟨hmem_ball, Set.mem_iInter₂.mpr fun t ht ↦ ?_⟩
    by_contra hgt
    have hlt : S < ‖gd^[t] (xTilde + ξ) - xTilde‖ := lt_of_not_ge (by simpa using hgt)
    have hdrop := pgd_escape_implies_energy_drop hL hη hη_le hr.le hrS hT
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) hf hLip_g hmem_ball hlt hΔ_eff
    have hbad' : f xTilde - Δ_esc < f ((fun u ↦ u - η • g u)^[T] (xTilde + ξ)) := hξ_bad
    exact absurd hdrop (not_le_of_gt hbad')
  have htrans_K :
      μ ((fun ξ : E ↦ xTilde + ξ) ⁻¹' K_stuck) = μ K_stuck := by
    have hmp : MeasurePreserving (fun ξ : E ↦ xTilde + ξ) μ μ := measurePreserving_add_left μ xTilde
    exact hmp.measure_preimage hK_meas.nullMeasurableSet
  have htrans_ball : μ (Metric.closedBall xTilde r) = μ (Metric.closedBall (0 : E) r) := by
    have heq : Metric.closedBall (0 : E) r =
        (fun ξ : E ↦ xTilde + ξ) ⁻¹' Metric.closedBall xTilde r := by
      ext ξ
      simp [Metric.mem_closedBall, dist_eq_norm]
    rw [heq]
    exact ((measurePreserving_add_left μ xTilde).measure_preimage
      Metric.isClosed_closedBall.measurableSet.nullMeasurableSet).symm
  have hball_pos : 0 < μ (Metric.closedBall (0 : E) r) :=
    (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hr)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hball_lt : μ (Metric.closedBall (0 : E) r) < ⊤ :=
    (isCompact_closedBall (0 : E) r).measure_lt_top
  calc uniformBallMeasure μ r {ξ : E | f xTilde - Δ_esc < f (gd^[T] (xTilde + ξ))}
      = (μ (Metric.closedBall (0 : E) r))⁻¹ *
          μ ({ξ : E | f xTilde - Δ_esc < f (gd^[T] (xTilde + ξ))} ∩
            Metric.closedBall (0 : E) r) := by
          simp only [uniformBallMeasure, Measure.coe_smul, Pi.smul_apply, smul_eq_mul]
          rw [Measure.restrict_apply' Metric.isClosed_closedBall.measurableSet]
    _ = (μ (Metric.closedBall (0 : E) r))⁻¹ *
          μ (Metric.closedBall (0 : E) r ∩
            {ξ : E | f xTilde - Δ_esc < f (gd^[T] (xTilde + ξ))}) := by
          rw [inter_comm]
    _ ≤ (μ (Metric.closedBall (0 : E) r))⁻¹ * μ ((fun ξ : E ↦ xTilde + ξ) ⁻¹' K_stuck) :=
          mul_le_mul_of_nonneg_left (measure_mono hbad_sub) (by positivity)
    _ = (μ (Metric.closedBall (0 : E) r))⁻¹ * μ K_stuck := by rw [htrans_K]
    _ ≤ (μ (Metric.closedBall (0 : E) r))⁻¹ *
          (ENNReal.ofReal (√((Module.finrank ℝ E : ℝ) + 1) * δ₀ / r) *
            μ (Metric.closedBall xTilde r)) := by
          gcongr
    _ = ENNReal.ofReal (√((Module.finrank ℝ E : ℝ) + 1) * δ₀ / r) *
          ((μ (Metric.closedBall (0 : E) r))⁻¹ * μ (Metric.closedBall (0 : E) r)) := by
          rw [htrans_ball]
          ring
    _ = ENNReal.ofReal (√((Module.finrank ℝ E : ℝ) + 1) * δ₀ / r) := by
          rw [ENNReal.inv_mul_cancel hball_pos.ne' hball_lt.ne, mul_one]

/-- Constructive multi-epoch stochastic perturbed gradient descent checkpoint process on
`Ω = Fin M → E`. At each epoch `m`, if `‖g y‖ > ε` it performs a deterministic gradient step;
if `‖g y‖ ≤ ε` and `B y` has negative curvature `< -√(ρ ε)` it adds perturbation `ω m` and runs
`T` deterministic gradient steps; otherwise it stays at the second-order stationary point `y`. -/
noncomputable def pgdEpochIterate {M : ℕ} (g : E → E) (B : E → E →L[ℝ] E)
    (η ε ρ : ℝ) (T : ℕ) (x₀ : E) : ℕ → (Fin M → E) → E
  | 0, _ => x₀
  | m + 1, ω =>
    letI := Classical.propDecidable
    let y := pgdEpochIterate g B η ε ρ T x₀ m ω
    if ε < ‖g y‖ then y - η • g y
    else if hm : m < M then
      if ∃ z : E, ⟪B y z, z⟫_ℝ < -√(ρ * ε) * ‖z‖ ^ 2 then
        (fun u ↦ u - η • g u)^[T] (y + ω ⟨m, hm⟩)
      else y
    else y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma pgdEpochIterate_indep_ge {M : ℕ} (g : E → E) (B : E → E →L[ℝ] E)
    (η ε ρ : ℝ) (T : ℕ) (x₀ : E) :
    ∀ m : ℕ, ∀ ω₁ ω₂ : Fin M → E,
      (∀ j : Fin M, (j : ℕ) < m → ω₁ j = ω₂ j) →
      pgdEpochIterate g B η ε ρ T x₀ m ω₁ = pgdEpochIterate g B η ε ρ T x₀ m ω₂
  | 0, _, _, _ => rfl
  | m + 1, ω₁, ω₂, hagree => by
    have hprev : pgdEpochIterate g B η ε ρ T x₀ m ω₁ = pgdEpochIterate g B η ε ρ T x₀ m ω₂ :=
      pgdEpochIterate_indep_ge g B η ε ρ T x₀ m ω₁ ω₂
        (fun j hj ↦ hagree j (Nat.lt_succ_of_lt hj))
    dsimp only [pgdEpochIterate]
    rw [hprev]
    split_ifs with h1 hm h2
    · rfl
    · have hcoord : ω₁ ⟨m, hm⟩ = ω₂ ⟨m, hm⟩ := hagree ⟨m, hm⟩ (Nat.lt_succ_self m)
      rw [hcoord]
    · rfl
    · rfl

private lemma measurable_pgdEpochIterate {M : ℕ} {g : E → E} {B : E → E →L[ℝ] E}
    (hg_cont : Continuous g) (hB_cont : Continuous B)
    (η ε ρ : ℝ) (T : ℕ) (x₀ : E) :
    ∀ m : ℕ, Measurable (pgdEpochIterate (M := M) g B η ε ρ T x₀ m)
  | 0 => measurable_const
  | m + 1 => by
    classical
    have ihm : Measurable (pgdEpochIterate (M := M) g B η ε ρ T x₀ m) :=
      measurable_pgdEpochIterate hg_cont hB_cont η ε ρ T x₀ m
    have hopen_grad : IsOpen {y : E | ε < ‖g y‖} :=
      isOpen_lt continuous_const hg_cont.norm
    have hopen_neg : IsOpen {y : E | ∃ z : E, ⟪B y z, z⟫_ℝ < -√(ρ * ε) * ‖z‖ ^ 2} := by
      have heq : {y : E | ∃ z : E, ⟪B y z, z⟫_ℝ < -√(ρ * ε) * ‖z‖ ^ 2} =
          ⋃ z : E, {y : E | ⟪B y z, z⟫_ℝ < -√(ρ * ε) * ‖z‖ ^ 2} := by
        ext y; simp
      rw [heq]
      refine isOpen_iUnion fun z ↦ ?_
      have hcont : Continuous (fun y : E ↦ ⟪B y z, z⟫_ℝ) :=
        ((hB_cont.clm_apply continuous_const).inner continuous_const)
      exact isOpen_lt hcont continuous_const
    have hgd_cont : Continuous (fun u : E ↦ u - η • g u) :=
      continuous_id.sub (continuous_const.smul hg_cont)
    dsimp only [pgdEpochIterate]
    refine Measurable.ite (hopen_grad.measurableSet.preimage ihm)
      (ihm.sub ((hg_cont.measurable.comp ihm).const_smul η)) ?_
    by_cases hm : m < M
    · have hmeas_neg : MeasurableSet
          {ω : Fin M → E | ∃ z : E, ⟪B (pgdEpochIterate g B η ε ρ T x₀ m ω) z, z⟫_ℝ <
            -√(ρ * ε) * ‖z‖ ^ 2} :=
        hopen_neg.measurableSet.preimage ihm
      let body : (Fin M → E) → E := fun ω ↦
        (fun u ↦ u - η • g u)^[T] (pgdEpochIterate g B η ε ρ T x₀ m ω + ω ⟨m, hm⟩)
      have hbody_meas : Measurable body :=
        (hgd_cont.iterate T).measurable.comp (ihm.add (measurable_pi_apply (⟨m, hm⟩ : Fin M)))
      simpa only [hm, ↓reduceDIte] using Measurable.ite hmeas_neg hbody_meas ihm
    · simpa only [hm, ↓reduceDIte] using ihm

/-- **High-probability second-order complexity of Perturbed Gradient Descent** `[jin2017]`:
under `L`-Lipschitz gradient `g`, `ρ`-Lipschitz Hessian `B`, objective lower bound `fStar ≤ f z`,
and per-epoch perturbation parameters `(r, S, δ₀, Δ_esc, T)` satisfying the Jin et al. coupling
conditions with `(M : ℝ) * (√(finrank ℝ E + 1) * δ₀ / r) ≤ δ` and
`f x₀ - fStar < (M : ℝ) * min ((η / 2) * ε ^ 2) Δ_esc`, running the stochastic PGD process
`pgdEpochIterate` with independent uniform perturbations `ω m ~ uniformBallMeasure μ r` visits an
`(ε, √(ρ ε))`-second-order stationary point within `M` epochs (at most `M * max 1 T` total steps)
with probability at least `1 - δ` (and failure probability at most `δ`). -/
@[main_result, cite jin2017 "Theorem 3, PGD second-order complexity with high probability",
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := bestIterate) (rate :=
      "O((f(x_0)-f*)/min(eta eps^2, Delta_esc)) epochs w.p. >= 1 - delta")]
theorem pgd_second_order_complexity_whp
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} {g : E → E} {B : E → E →L[ℝ] E} {x₀ : E}
    {L ρ η ε fStar r S δ₀ Δ_esc δ : ℝ} {T M : ℕ}
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hη : 0 < η) (hη_le : η * L ≤ 1)
    (hε : 0 < ε) (hr : 0 < r) (hrS : r ≤ S) (hδ₀ : 0 < δ₀) (hΔ : 0 < Δ_esc)
    (_hδ : 0 ≤ δ) (hT : 1 ≤ T)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hLip_g : LipschitzWith (Real.toNNReal L) g)
    (hB_deriv : ∀ z, HasFDerivAt g (B z) z)
    (hB_lip : ∀ u v, ‖B u - B v‖ ≤ ρ * ‖u - v‖)
    (hB_norm : ∀ z, ‖B z‖ ≤ L)
    (hlb : ∀ z, fStar ≤ f z)
    (hsmall : 4 * (T : ℝ) * η * ρ * S ≤ 1)
    (hesc : 4 * S < (1 + η * √(ρ * ε)) ^ T * δ₀)
    (hΔ_cond : ε * r + (L / 2) * r ^ 2 + Δ_esc ≤ (S - r) ^ 2 / (2 * η * (T : ℝ)))
    (hδ_cond : (M : ℝ) * (√((Module.finrank ℝ E : ℝ) + 1) * δ₀ / r) ≤ δ)
    (hM : f x₀ - fStar < (M : ℝ) * min ((η / 2) * ε ^ 2) Δ_esc) :
    let ℙ : Measure (Fin M → E) := Measure.pi (fun _ : Fin M ↦ uniformBallMeasure μ r)
    let y : ℕ → (Fin M → E) → E := pgdEpochIterate g B η ε ρ T x₀
    let SOSP : E → Prop := fun z ↦
      ‖g z‖ ≤ ε ∧ ∀ v : E, -√(ρ * ε) * ‖v‖ ^ 2 ≤ ⟪B z v, v⟫_ℝ
    ℙ {ω : Fin M → E | ¬ ∃ m : Fin M, SOSP (y m ω)} ≤ ENNReal.ofReal δ ∧
      1 - ENNReal.ofReal δ ≤ ℙ {ω : Fin M → E | ∃ m : Fin M, SOSP (y m ω)} := by
  intro ℙ y SOSP
  have hM_pos : 0 < M := by
    by_contra h0
    have hMz : M = 0 := Nat.eq_zero_of_not_pos h0
    rw [hMz, Nat.cast_zero, zero_mul] at hM
    linarith [hlb x₀]
  obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM_pos.ne'
  have : IsProbabilityMeasure (uniformBallMeasure μ r) :=
    isProbabilityMeasure_uniformBallMeasure μ hr
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun z ↦ (hf z).continuousAt
  have hg_cont : Continuous g := hLip_g.continuous
  have hB_cont : Continuous B := by
    rw [Metric.continuous_iff]
    intro u εB hεB
    refine ⟨εB / (ρ + 1), by positivity, fun v hv ↦ ?_⟩
    rw [dist_eq_norm] at hv ⊢
    calc ‖B v - B u‖ ≤ ρ * ‖v - u‖ := hB_lip v u
      _ ≤ (ρ + 1) * ‖v - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (ρ + 1) * (εB / (ρ + 1)) := mul_lt_mul_of_pos_left hv (by positivity)
      _ = εB := mul_div_cancel₀ εB (by positivity)
  have hy_meas : ∀ m : ℕ, Measurable (y m) :=
    measurable_pgdEpochIterate hg_cont hB_cont η ε ρ T x₀
  have hopen_neg : IsOpen {z : E | ∃ v : E, ⟪B z v, v⟫_ℝ < -√(ρ * ε) * ‖v‖ ^ 2} := by
    have heq : {z : E | ∃ v : E, ⟪B z v, v⟫_ℝ < -√(ρ * ε) * ‖v‖ ^ 2} =
        ⋃ v : E, {z : E | ⟪B z v, v⟫_ℝ < -√(ρ * ε) * ‖v‖ ^ 2} := by
      ext z; simp
    rw [heq]
    refine isOpen_iUnion fun v ↦ ?_
    exact isOpen_lt ((hB_cont.clm_apply continuous_const).inner continuous_const) continuous_const
  let Fail : Fin (M' + 1) → Set (Fin (M' + 1) → E) := fun m ↦
    {ω : Fin (M' + 1) → E |
      ‖g (y m.1 ω)‖ ≤ ε ∧
      (∃ v : E, ⟪B (y m.1 ω) v, v⟫_ℝ < -√(ρ * ε) * ‖v‖ ^ 2) ∧
      f (y m.1 ω) - Δ_esc < f (y (m.1 + 1) ω)}
  have hFail_meas : ∀ m : Fin (M' + 1), MeasurableSet (Fail m) := by
    intro m
    have hm1 : MeasurableSet {ω | ‖g (y m.1 ω)‖ ≤ ε} :=
      (hy_meas m.1) (isClosed_le hg_cont.norm continuous_const).measurableSet
    have hm2 : MeasurableSet {ω | ∃ v : E, ⟪B (y m.1 ω) v, v⟫_ℝ < -√(ρ * ε) * ‖v‖ ^ 2} :=
      (hy_meas m.1) hopen_neg.measurableSet
    have hm3 : MeasurableSet {ω | f (y m.1 ω) - Δ_esc < f (y (m.1 + 1) ω)} :=
      measurableSet_lt ((hf_cont.measurable.comp (hy_meas m.1)).sub_const Δ_esc)
        (hf_cont.measurable.comp (hy_meas (m.1 + 1)))
    exact hm1.inter (hm2.inter hm3)
  let p_ep : ENNReal := ENNReal.ofReal (√((Module.finrank ℝ E : ℝ) + 1) * δ₀ / r)
  have hFail_prob : ∀ m : Fin (M' + 1), ℙ (Fail m) ≤ p_ep := by
    intro m
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M' + 1) ↦ E) m
    have hmp : MeasurePreserving e ℙ
        ((uniformBallMeasure μ r).prod
          (Measure.pi fun j : Fin M' ↦ uniformBallMeasure μ r)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (M' + 1) ↦ uniformBallMeasure μ r) m
    have hprod_eq : ℙ (Fail m) =
        ((uniformBallMeasure μ r).prod
          (Measure.pi fun j : Fin M' ↦ uniformBallMeasure μ r)) (e.symm ⁻¹' Fail m) := by
      have hpre : Fail m = e ⁻¹' (e.symm ⁻¹' Fail m) := by
        ext ω; simp
      conv_lhs => rw [hpre]
      exact hmp.measure_preimage (e.symm.measurable (hFail_meas m)).nullMeasurableSet
    rw [hprod_eq, Measure.prod_apply_symm (e.symm.measurable (hFail_meas m))]
    have hinner_le : ∀ ω' : Fin M' → E,
        uniformBallMeasure μ r ((fun ξ : E ↦ (ξ, ω')) ⁻¹' (e.symm ⁻¹' Fail m)) ≤ p_ep := by
      intro ω'
      let ω₀ : Fin (M' + 1) → E := e.symm (0, ω')
      let xTilde : E := y m.1 ω₀
      have hxTilde_eq : ∀ ξ : E, pgdEpochIterate g B η ε ρ T x₀ m.1 (e.symm (ξ, ω')) = xTilde := by
        intro ξ
        refine pgdEpochIterate_indep_ge g B η ε ρ T x₀ m.1 (e.symm (ξ, ω')) ω₀ fun j hj ↦ ?_
        have hne : j ≠ m := Fin.ne_of_lt hj
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
        subst hi
        change e.symm (ξ, ω') (m.succAbove i) = e.symm (0, ω') (m.succAbove i)
        simp [e, Fin.insertNth_apply_succAbove]
      by_cases hcond : ‖g xTilde‖ ≤ ε ∧
          (∃ v : E, ⟪B xTilde v, v⟫_ℝ < -√(ρ * ε) * ‖v‖ ^ 2)
      · have hslice_sub : ((fun ξ : E ↦ (ξ, ω')) ⁻¹' (e.symm ⁻¹' Fail m)) ⊆
            {ξ : E | f xTilde - Δ_esc < f ((fun u ↦ u - η • g u)^[T] (xTilde + ξ))} := by
          intro ξ hξ
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fail] at hξ
          have hy_eq : pgdEpochIterate g B η ε ρ T x₀ m.1 (e.symm (ξ, ω')) = xTilde :=
            hxTilde_eq ξ
          have hcoord : e.symm (ξ, ω') m = ξ := by simp [e]
          have hnot_grad : ¬ ε < ‖g xTilde‖ := not_lt.mpr hcond.1
          have hy_next : pgdEpochIterate g B η ε ρ T x₀ (m.1 + 1) (e.symm (ξ, ω')) =
              (fun u ↦ u - η • g u)^[T] (xTilde + ξ) := by
            dsimp only [pgdEpochIterate]
            rw [hy_eq]
            simp only [hnot_grad, ↓reduceIte, m.isLt, ↓reduceDIte, hcond.2, hcoord]
          dsimp only [y] at hξ
          rw [hy_eq, hy_next] at hξ
          exact hξ.2.2
        have hep := pgd_epoch_escape_prob μ hL hρ hη hη_le hε.le hr hrS hδ₀ hT hf hLip_g
          hB_deriv (fun z ↦ hB_lip z xTilde) (hB_norm xTilde) hcond.1 hcond.2 hsmall hesc hΔ_cond
        exact (measure_mono hslice_sub).trans hep
      · have hempty : ((fun ξ : E ↦ (ξ, ω')) ⁻¹' (e.symm ⁻¹' Fail m)) = ∅ := by
          ext ξ
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Fail]
          dsimp only [y]
          rw [hxTilde_eq ξ]
          intro h
          exact hcond ⟨h.1, h.2.1⟩
        rw [hempty]
        simp
    have hlint : ∫⁻ ω' : Fin M' → E,
          uniformBallMeasure μ r ((fun ξ : E ↦ (ξ, ω')) ⁻¹' (e.symm ⁻¹' Fail m))
          ∂(Measure.pi fun _ : Fin M' ↦ uniformBallMeasure μ r) ≤
        ∫⁻ _ : Fin M' → E, p_ep ∂(Measure.pi fun _ : Fin M' ↦ uniformBallMeasure μ r) :=
      lintegral_mono hinner_le
    have hprob_rest : IsProbabilityMeasure
        (Measure.pi fun _ : Fin M' ↦ uniformBallMeasure μ r) := inferInstance
    simpa only [MeasureTheory.lintegral_const, hprob_rest.measure_univ, mul_one] using hlint
  have hunion_le : ℙ (⋃ m : Fin (M' + 1), Fail m) ≤ ENNReal.ofReal δ := by
    calc ℙ (⋃ m : Fin (M' + 1), Fail m)
        ≤ ∑' m : Fin (M' + 1), ℙ (Fail m) := measure_iUnion_le _
      _ = ∑ m : Fin (M' + 1), ℙ (Fail m) := tsum_fintype _
      _ ≤ ∑ _m : Fin (M' + 1), p_ep := Finset.sum_le_sum fun m _ ↦ hFail_prob m
      _ = ((M' + 1 : ℕ) : ENNReal) * p_ep := by simp
      _ = ENNReal.ofReal (((M' + 1 : ℕ) : ℝ) * (√((Module.finrank ℝ E : ℝ) + 1) * δ₀ / r)) := by
          have hnn : 0 ≤ √((Module.finrank ℝ E : ℝ) + 1) * δ₀ / r := by positivity
          rw [← ENNReal.ofReal_natCast (M' + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hδ_cond
  have hgood_sub : (⋃ m : Fin (M' + 1), Fail m)ᶜ ⊆
      {ω : Fin (M' + 1) → E | ∃ m : Fin (M' + 1), SOSP (y m.1 ω)} := by
    intro ω hω_good
    let k : ℕ → ℕ := Nat.rec 0 fun m km ↦
      if ε < ‖g (y m ω)‖ then km + 1 else km + max 1 T
    have hk_strict : StrictMono k := by
      refine strictMono_nat_of_lt_succ fun m ↦ ?_
      dsimp only [k]
      split_ifs
      · omega
      · have : 1 ≤ max 1 T := le_max_left 1 T
        omega
    let x_traj : ℕ → E := fun t ↦
      letI := Classical.propDecidable
      if h : ∃ m : ℕ, k m = t then y (Classical.choose h) ω else x₀
    have hx_at_k : ∀ m : ℕ, x_traj (k m) = y m ω := by
      intro m
      have hex : ∃ m' : ℕ, k m' = k m := ⟨m, rfl⟩
      have hch : Classical.choose hex = m := hk_strict.injective (Classical.choose_spec hex)
      classical
      simp [x_traj, hex, hch]
    have hgrad_step : ∀ m < M' + 1, ε < ‖g (x_traj (k m))‖ →
        k (m + 1) = k m + 1 ∧ x_traj (k (m + 1)) = x_traj (k m) - η • g (x_traj (k m)) := by
      intro m _ hm_grad
      rw [hx_at_k m] at hm_grad
      have hk_eq : k (m + 1) = k m + 1 := by
        change (if ε < ‖g (y m ω)‖ then k m + 1 else k m + max 1 T) = k m + 1
        simp [hm_grad]
      refine ⟨hk_eq, ?_⟩
      rw [hx_at_k (m + 1), hx_at_k m]
      dsimp only [y, pgdEpochIterate]
      dsimp only [y] at hm_grad
      simp only [hm_grad, ↓reduceIte]
    have hesc_step : ∀ m < M' + 1, ‖g (x_traj (k m))‖ ≤ ε →
        (∃ v : E, ⟪B (x_traj (k m)) v, v⟫_ℝ < -√(ρ * ε) * ‖v‖ ^ 2) →
        k (m + 1) ≤ k m + T ∧ f (x_traj (k (m + 1))) ≤ f (x_traj (k m)) - Δ_esc := by
      intro m hm hm_grad hm_curv
      rw [hx_at_k m] at hm_grad hm_curv
      have hnot_grad : ¬ ε < ‖g (y m ω)‖ := not_lt.mpr hm_grad
      have hk_eq : k (m + 1) = k m + max 1 T := by
        change (if ε < ‖g (y m ω)‖ then k m + 1 else k m + max 1 T) = k m + max 1 T
        simp [hnot_grad]
      have hmax_T : max 1 T = T := max_eq_right hT
      refine ⟨by rw [hk_eq, hmax_T], ?_⟩
      rw [hx_at_k (m + 1), hx_at_k m]
      have hnot_fail : ω ∉ Fail ⟨m, hm⟩ := fun hf_mem ↦
        hω_good (mem_iUnion.mpr ⟨⟨m, hm⟩, hf_mem⟩)
      by_contra hgt
      push Not at hgt
      exact hnot_fail ⟨hm_grad, hm_curv, hgt⟩
    have hx0_eq : x_traj 0 = x₀ := by
      rw [show (0 : ℕ) = k 0 from rfl, hx_at_k 0]
      rfl
    have hM' : f (x_traj 0) - fStar < ((M' + 1 : ℕ) : ℝ) * min ((η / 2) * ε ^ 2) Δ_esc := by
      rw [hx0_eq]
      exact hM
    have hcompl := pgd_second_order_complexity (x := x_traj) (k := k) hL hη hη_le hε hΔ hf
      hLip_g hlb rfl hgrad_step hesc_step hM'
    rcases hcompl with ⟨m, hm, _, hg_le, hB_ge⟩
    refine ⟨⟨m, hm⟩, ?_⟩
    rw [hx_at_k m] at hg_le hB_ge
    exact ⟨hg_le, hB_ge⟩
  have hbad_sub : {ω : Fin (M' + 1) → E | ¬ ∃ m : Fin (M' + 1), SOSP (y m.1 ω)} ⊆
      ⋃ m : Fin (M' + 1), Fail m := by
    intro ω hω
    by_contra hnot
    exact hω (hgood_sub hnot)
  have hbad_le : ℙ {ω : Fin (M' + 1) → E | ¬ ∃ m : Fin (M' + 1), SOSP (y m.1 ω)} ≤
      ENNReal.ofReal δ :=
    (measure_mono hbad_sub).trans hunion_le
  have hgood_meas :
      MeasurableSet {ω : Fin (M' + 1) → E | ∃ m : Fin (M' + 1), SOSP (y m.1 ω)} := by
    have heq : {ω : Fin (M' + 1) → E | ∃ m : Fin (M' + 1), SOSP (y m.1 ω)} =
        ⋃ m : Fin (M' + 1), (y m.1) ⁻¹' {z : E | SOSP z} := by
      ext ω; simp
    rw [heq]
    refine MeasurableSet.iUnion fun m ↦ (hy_meas m.1) ?_
    have hclosed_g : IsClosed {z : E | ‖g z‖ ≤ ε} := isClosed_le hg_cont.norm continuous_const
    have hclosed_B : IsClosed {z : E | ∀ v : E, -√(ρ * ε) * ‖v‖ ^ 2 ≤ ⟪B z v, v⟫_ℝ} := by
      have heqB : {z : E | ∀ v : E, -√(ρ * ε) * ‖v‖ ^ 2 ≤ ⟪B z v, v⟫_ℝ} =
          ⋂ v : E, {z : E | -√(ρ * ε) * ‖v‖ ^ 2 ≤ ⟪B z v, v⟫_ℝ} := by
        ext z; simp
      rw [heqB]
      refine isClosed_iInter fun v ↦ ?_
      exact isClosed_le continuous_const
        ((hB_cont.clm_apply continuous_const).inner continuous_const)
    exact (hclosed_g.inter hclosed_B).measurableSet
  have huniv : ℙ {ω : Fin (M' + 1) → E | ∃ m : Fin (M' + 1), SOSP (y m.1 ω)} +
      ℙ {ω : Fin (M' + 1) → E | ¬ ∃ m : Fin (M' + 1), SOSP (y m.1 ω)} = 1 := by
    have hcompl_eq : {ω : Fin (M' + 1) → E | ¬ ∃ m : Fin (M' + 1), SOSP (y m.1 ω)} =
        ({ω : Fin (M' + 1) → E | ∃ m : Fin (M' + 1), SOSP (y m.1 ω)})ᶜ := rfl
    rw [hcompl_eq, measure_add_measure_compl hgood_meas]
    exact (inferInstance : IsProbabilityMeasure ℙ).measure_univ
  refine ⟨hbad_le, ?_⟩
  have h1 : 1 ≤
      ℙ {ω : Fin (M' + 1) → E | ∃ m : Fin (M' + 1), SOSP (y m.1 ω)} + ENNReal.ofReal δ := by
    calc (1 : ENNReal)
        = ℙ {ω : Fin (M' + 1) → E | ∃ m : Fin (M' + 1), SOSP (y m.1 ω)} +
            ℙ {ω : Fin (M' + 1) → E | ¬ ∃ m : Fin (M' + 1), SOSP (y m.1 ω)} := huniv.symm
      _ ≤ ℙ {ω : Fin (M' + 1) → E | ∃ m : Fin (M' + 1), SOSP (y m.1 ω)} +
            ENNReal.ofReal δ := add_le_add_right hbad_le _
  exact tsub_le_iff_right.mpr h1

end FiniteDimPGD

end PerturbedGDPAC

end OptimizationDynamics
