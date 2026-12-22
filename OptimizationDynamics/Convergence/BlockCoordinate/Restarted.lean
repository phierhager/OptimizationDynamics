/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/CoordinateDescent/RestartedDescent.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026y]).
Changes: shared actual rational acceleration and monotone restarts, constructed minima
from block regularity and PL, existing product laws, and finite-prefix factorization.
-/

module

public import OptimizationDynamics.Dynamics.RestartedAcceleratedBlockGradient
public import OptimizationDynamics.Dynamics.GradientDescent
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
import OptimizationDynamics.Convergence.BlockCoordinate.Accelerated
import OptimizationDynamics.Convergence.GradientDescent.QuadraticGrowth
import OptimizationDynamics.Operator.BlockSmoothGradient
import OptimizationDynamics.Foundations.Probability.FinitePrefix
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-! # Actual accelerated coordinate restart rates from block regularity and PL -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

omit [Fintype ι] [DecidableEq ι] in
private lemma exists_finite_prefix_factor {A : Type*} (n : ℕ) (T : (ℕ → ι) → A)
    (hT : ∀ ω ω', (∀ k < n, ω k = ω' k) → T ω = T ω') :
    ∃ F : (Fin n → ι) → A, ∀ ω, T ω = F (ω ∘ Fin.val) := by
  classical
  let extend (u : Fin n → ι) (k : ℕ) : ι :=
    if hk : k < n then u ⟨k, hk⟩ else Classical.choice (inferInstance : Nonempty ι)
  refine ⟨fun u ↦ T (extend u), fun ω ↦ hT ω (extend (ω ∘ Fin.val)) ?_⟩
  intro k hk
  simp [extend, hk]

private lemma accepted_objective {A : Type*} (f : A → ℝ) (x y : A) :
    f (if f y ≤ f x then y else x) = min (f y) (f x) := by
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

private lemma integrable_accelerated_observable (p : PMF ι) (L : ι → ℝ)
    (g : PiLp 2 E → PiLp 2 E) (x : PiLp 2 E) (n : ℕ)
    (ψ : (PiLp 2 E × PiLp 2 E) → ℝ) :
    Integrable (fun ω ↦ ψ (acceleratedBlockGradient L g (x, x) ω n))
      (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) := by
  obtain ⟨F, hF⟩ := exists_finite_prefix_factor n
    (fun ω ↦ acceleratedBlockGradient L g (x, x) ω n)
    (fun _ _ hh ↦ acceleratedBlockGradient_congr_prefix L g (x, x) hh)
  simp_rw [hF]
  exact integrable_infinitePi_finPrefix (fun _ : ℕ ↦ p) n (fun u ↦ ψ (F u))

private lemma integrable_restarted_observable (p : PMF ι) (f : PiLp 2 E → ℝ)
    (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E) (K : ℕ → ℕ) (x₀ : PiLp 2 E) (r : ℕ)
    (ψ : PiLp 2 E → ℝ) :
    Integrable (fun ω ↦ ψ (restartedAcceleratedBlockGradient f L g K x₀ ω r))
      (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) := by
  obtain ⟨F, hF⟩ := exists_finite_prefix_factor (∑ t ∈ Finset.range r, K t)
    (fun ω ↦ restartedAcceleratedBlockGradient f L g K x₀ ω r)
    (fun _ _ hh ↦ restartedAcceleratedBlockGradient_congr_prefix f L g K x₀ hh)
  simp_rw [hF]
  exact integrable_infinitePi_finPrefix (fun _ : ℕ ↦ p) _ (fun u ↦ ψ (F u))

private lemma integral_restarted_epoch (p : PMF ι) (f : PiLp 2 E → ℝ) (L : ι → ℝ)
    (g : PiLp 2 E → PiLp 2 E) (K : ℕ → ℕ) (x₀ : PiLp 2 E) (r : ℕ) (fmin : ℝ) :
    let ν := Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)
    (∫ ω, (f (restartedAcceleratedBlockGradient f L g K x₀ ω (r + 1)) - fmin) ∂ν) =
      ∫ ω, (∫ η,
        (let x := restartedAcceleratedBlockGradient f L g K x₀ ω r
         min (f (acceleratedBlockGradient L g (x, x) η (K r)).1) (f x) - fmin) ∂ν) ∂ν := by
  intro ν
  obtain ⟨X, hX⟩ := exists_finite_prefix_factor (∑ t ∈ Finset.range r, K t)
    (fun ω ↦ restartedAcceleratedBlockGradient f L g K x₀ ω r)
    (fun _ _ hh ↦ restartedAcceleratedBlockGradient_congr_prefix f L g K x₀ hh)
  choose A hA using fun x : PiLp 2 E ↦ exists_finite_prefix_factor (K r)
    (fun η ↦ acceleratedBlockGradient L g (x, x) η (K r))
    (fun _ _ hh ↦ acceleratedBlockGradient_congr_prefix L g (x, x) hh)
  let F (u : Fin (∑ t ∈ Finset.range r, K t) → ι) (v : Fin (K r) → ι) : ℝ :=
    min (f (A (X u) v).1) (f (X u)) - fmin
  have hsplit : (fun ω ↦ f (restartedAcceleratedBlockGradient f L g K x₀ ω (r + 1)) - fmin) =
      fun ω ↦ F (ω ∘ Fin.val) (fun j ↦ ω ((∑ t ∈ Finset.range r, K t) + j.1)) := by
    funext ω
    rw [restartedAcceleratedBlockGradient_succ]
    dsimp only
    rw [accepted_objective f, hX, hA]
    rfl
  rw [hsplit, integral_infinitePi_finPrefix_block_iid]
  congr 1
  ext ω
  congr 1
  ext η
  dsimp only [F]
  rw [hX, hA]

private lemma accelerated_epoch_expected_gap_le [∀ i, CompleteSpace (E i)]
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ} {B μ fmin : ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (hf : ConvexOn ℝ univ f) (hB : 0 < B) (hbound : ∀ i, L i ≤ B)
    (hμ : 0 < μ) (hPL : IsPolyakLojasiewicz μ f g fmin) (hlower : ∀ x, fmin ≤ f x)
    (x : PiLp 2 E) (n : ℕ) :
    let M : ℝ := Fintype.card ι
    let ν := Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype ι).toMeasure)
    (∫ ω, (min (f (acceleratedBlockGradient L g (x, x) ω (n + 1)).1) (f x) - fmin) ∂ν) ≤
      (4 * M ^ 2 / ((n : ℝ) + 2 * M) ^ 2 * (1 - M⁻¹ + B / μ)) * (f x - fmin) := by
  intro M ν
  let C : NNReal := ⟨M * B, by positivity⟩
  have hC : 0 < (C : ℝ) := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hB
  have hglobal : LipschitzWith C g :=
    lipschitzWith_gradient_of_convex_block_regular hF (fun i ↦ (hL i).le) hLip hf hB hbound
  obtain ⟨xStar, hcost, hmin, _, hgrowth⟩ := polyakLojasiewicz_nearest_minimizer_of_convex
    hF hglobal hC hμ hPL hlower hf x
  have hnorm : ‖x - xStar‖ ^ 2 ≤ (2 / μ) * (f x - fmin) := by
    calc
      _ ≤ (f x - fmin) / (μ / 2) := (le_div_iff₀ (half_pos hμ)).mpr (by
        nlinarith only [hgrowth])
      _ = _ := by field_simp
  have hW : (∑ i, L i * ‖(x - xStar) i‖ ^ 2) ≤ B * ‖x - xStar‖ ^ 2 := by
    have hh := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_right (hbound i) (sq_nonneg ‖(x - xStar) i‖)
    rwa [← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2] at hh
  have hhalf : (1 / 2 : ℝ) * (∑ i, L i * ‖(x - xStar) i‖ ^ 2) ≤
      (B / μ) * (f x - fmin) := by
    have hn := mul_le_mul_of_nonneg_left hnorm hB.le
    have hh := mul_le_mul_of_nonneg_left hW (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simp only [div_eq_mul_inv] at hn ⊢
    nlinarith only [hn, hh]
  have hr := (acceleratedBlockGradient_expected_objective_le hF hL hLip hf x xStar hmin n).2
  rw [hcost] at hr
  have hmono : (∫ ω, (min (f (acceleratedBlockGradient L g (x, x) ω (n + 1)).1) (f x) - fmin) ∂ν) ≤
      ∫ ω, (f (acceleratedBlockGradient L g (x, x) ω (n + 1)).1 - fmin) ∂ν := by
    apply integral_mono
      (integrable_accelerated_observable (PMF.uniformOfFintype ι) L g x (n + 1)
        (fun s ↦ min (f s.1) (f x) - fmin))
      (integrable_accelerated_observable (PMF.uniformOfFintype ι) L g x (n + 1)
        (fun s ↦ f s.1 - fmin))
    intro ω
    exact sub_le_sub_right (min_le_left _ _) fmin
  have he : (1 - M⁻¹) * (f x - fmin) +
      (1 / 2 : ℝ) * (∑ i, L i * ‖(x - xStar) i‖ ^ 2) ≤
      (1 - M⁻¹ + B / μ) * (f x - fmin) := by nlinarith only [hhalf]
  exact hmono.trans (hr.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)))

/-- The actual disjoint-epoch restarted trajectory has the product of its derived
epoch factors as an expected PL objective envelope for every schedule, including
empty and short epochs. This differs from [paperlib2026y] by using rational shared
acceleration, constructed minima from the original block hypotheses, and the existing
fresh-epoch product law, without a supplied minimizer or assumed epoch contraction. -/
@[main_result, cite paperlib2026y (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := blockCoordinate) (mode := inExpectation)
    (rate := "Product of derived epoch factors for actual accelerated coordinate restarts")]
theorem restartedAcceleratedBlockGradient_expected_objective_le [∀ i, CompleteSpace (E i)]
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ} {B μ fmin : ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (hf : ConvexOn ℝ univ f) (hB : 0 < B) (hbound : ∀ i, L i ≤ B)
    (hμ : 0 < μ) (hPL : IsPolyakLojasiewicz μ f g fmin) (hlower : ∀ x, fmin ≤ f x)
    (K : ℕ → ℕ) (x₀ : PiLp 2 E) (R : ℕ) :
    let M : ℝ := Fintype.card ι
    let ν := Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype ι).toMeasure)
    let q : ℕ → ℝ := fun r ↦ if K r = 0 then 1 else
      min 1 (4 * M ^ 2 / (((K r - 1 : ℕ) : ℝ) + 2 * M) ^ 2 * (1 - M⁻¹ + B / μ))
    0 ≤ (∫ ω, (f (restartedAcceleratedBlockGradient f L g K x₀ ω R) - fmin) ∂ν) ∧
      (∫ ω, (f (restartedAcceleratedBlockGradient f L g K x₀ ω R) - fmin) ∂ν) ≤
        (∏ r ∈ Finset.range R, q r) * (f x₀ - fmin) := by
  classical
  intro M ν q
  let S (r : ℕ) (ω : ℕ → ι) := restartedAcceleratedBlockGradient f L g K x₀ ω r
  let F (r : ℕ) := ∫ ω, (f (S r ω) - fmin) ∂ν
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hM₁ : 1 ≤ M := by
    have hh : 1 ≤ Fintype.card ι := Fintype.card_pos
    change (1 : ℝ) ≤ (Fintype.card ι : ℝ)
    exact_mod_cast hh
  have hcoef : 0 ≤ 1 - M⁻¹ + B / μ := by
    have hh := inv_le_one_of_one_le₀ hM₁
    linarith only [hh, (div_pos hB hμ).le]
  have hq (r : ℕ) : 0 ≤ q r := by
    dsimp only [q]
    split_ifs
    · exact zero_le_one
    · exact le_min zero_le_one (mul_nonneg (by positivity) hcoef)
  have hinner (r : ℕ) (x : PiLp 2 E) :
      (∫ η, (min (f (acceleratedBlockGradient L g (x, x) η (K r)).1) (f x) - fmin) ∂ν) ≤
        q r * (f x - fmin) := by
    by_cases hk : K r = 0
    · simp only [q, hk, ite_true, acceleratedBlockGradient_zero,
        min_self, integral_const, probReal_univ, one_smul, one_mul]
      exact le_rfl
    · have hmono :
          (∫ η, (min (f (acceleratedBlockGradient L g (x, x) η (K r)).1) (f x) - fmin) ∂ν) ≤
            f x - fmin := by
        calc
          _ ≤ ∫ _ : ℕ → ι, (f x - fmin) ∂ν := integral_mono
            (integrable_accelerated_observable (PMF.uniformOfFintype ι) L g x (K r)
              (fun s ↦ min (f s.1) (f x) - fmin)) (integrable_const _)
            (fun η ↦ sub_le_sub_right (min_le_right _ _) fmin)
          _ = _ := by simp
      dsimp only [q]
      rw [ite_eq_right hk]
      let a : ℝ := 4 * M ^ 2 / (((K r - 1 : ℕ) : ℝ) + 2 * M) ^ 2 * (1 - M⁻¹ + B / μ)
      change _ ≤ min 1 a * (f x - fmin)
      by_cases ha : a ≤ 1
      · rw [min_eq_right ha]
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk
        have hh := accelerated_epoch_expected_gap_le hF hL hLip hf hB hbound hμ hPL hlower x n
        simpa only [a, hn, Nat.succ_eq_add_one, Nat.add_sub_cancel] using hh
      · rw [min_eq_left (le_of_not_ge ha), one_mul]
        exact hmono
  have hrec (r : ℕ) : F (r + 1) ≤ q r * F r := by
    change (∫ ω, (f (restartedAcceleratedBlockGradient f L g K x₀ ω (r + 1)) - fmin) ∂ν) ≤ _
    rw [integral_restarted_epoch]
    have hh := integral_mono
      (integrable_restarted_observable (PMF.uniformOfFintype ι) f L g K x₀ r
        (fun x ↦ ∫ η, (min (f (acceleratedBlockGradient L g (x, x) η (K r)).1) (f x) - fmin) ∂ν))
      (integrable_restarted_observable (PMF.uniformOfFintype ι) f L g K x₀ r
        (fun x ↦ q r * (f x - fmin)))
      (fun ω ↦ hinner r (restartedAcceleratedBlockGradient f L g K x₀ ω r))
    simpa only [integral_const_mul] using hh
  have hF₀ : F 0 = f x₀ - fmin := by
    simp [F, S]
  have hrate (r : ℕ) : F r ≤ (∏ t ∈ Finset.range r, q t) * (f x₀ - fmin) := by
    induction r with
    | zero => rw [hF₀]; simp
    | succ r ih =>
      calc
        _ ≤ q r * F r := hrec r
        _ ≤ q r * ((∏ t ∈ Finset.range r, q t) * (f x₀ - fmin)) :=
          mul_le_mul_of_nonneg_left ih (hq r)
        _ = (∏ t ∈ Finset.range (r + 1), q t) * (f x₀ - fmin) := by
          rw [Finset.prod_range_succ]
          ring
  exact ⟨integral_nonneg fun ω ↦ sub_nonneg.mpr (hlower (S R ω)), hrate R⟩

/-- A fixed positive epoch length satisfying an explicit numerical threshold gives
geometric expected objective convergence of the actual restarted path. This differs from
[paperlib2026y] by deriving the epoch factor for the shared rational schedule,
constructing the minimum from PL, and using fresh disjoint actual sample blocks. -/
@[main_result, cite paperlib2026y (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := blockCoordinate) (mode := inExpectation)
    (rate := "Actual fixed-period accelerated coordinate restarts with geometric expected PL gaps")]
theorem restartedAcceleratedBlockGradient_expected_objective_le_of_fixed_period
    [∀ i, CompleteSpace (E i)]
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ} {B μ fmin ζ : ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (hf : ConvexOn ℝ univ f) (hB : 0 < B) (hbound : ∀ i, L i ≤ B)
    (hμ : 0 < μ) (hPL : IsPolyakLojasiewicz μ f g fmin) (hlower : ∀ x, fmin ≤ f x)
    {k : ℕ} (hk : 0 < k) (hζ : ζ ∈ Ioo 0 1)
    (hperiod : 4 * (Fintype.card ι : ℝ) ^ 2 /
      (((k - 1 : ℕ) : ℝ) + 2 * (Fintype.card ι : ℝ)) ^ 2 *
        (1 - (Fintype.card ι : ℝ)⁻¹ + B / μ) ≤ ζ)
    (x₀ : PiLp 2 E) (R : ℕ) :
    let ν := Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype ι).toMeasure)
    (∫ ω, (f (restartedAcceleratedBlockGradient f L g (fun _ ↦ k) x₀ ω R) - fmin) ∂ν) ≤
      ζ ^ R * (f x₀ - fmin) := by
  intro ν
  have hr := (restartedAcceleratedBlockGradient_expected_objective_le hF hL hLip hf
    hB hbound hμ hPL hlower (fun _ ↦ k) x₀ R).2
  simp only [ite_eq_right hk.ne', Finset.prod_const, Finset.card_range] at hr
  let M : ℝ := Fintype.card ι
  let a : ℝ := 4 * M ^ 2 / (((k - 1 : ℕ) : ℝ) + 2 * M) ^ 2 * (1 - M⁻¹ + B / μ)
  have hM₁ : 1 ≤ M := by
    have hh : 1 ≤ Fintype.card ι := Fintype.card_pos
    change (1 : ℝ) ≤ (Fintype.card ι : ℝ)
    exact_mod_cast hh
  have hcoef : 0 ≤ 1 - M⁻¹ + B / μ := by
    linarith only [inv_le_one_of_one_le₀ hM₁, (div_pos hB hμ).le]
  have ha : 0 ≤ a := mul_nonneg (by positivity) hcoef
  have hh := pow_le_pow_left₀ (le_min zero_le_one ha)
    ((min_le_right 1 a).trans hperiod) R
  exact hr.trans (mul_le_mul hh le_rfl (sub_nonneg.mpr (hlower x₀)) (pow_nonneg hζ.1.le R))

/-- An explicitly constructed positive period halves expected suboptimality at every
restart. This differs from [paperlib2026y] by choosing a ceiling directly from the
derived rational epoch factor; neither an epoch length nor its contraction is supplied. -/
@[main_result, cite paperlib2026y (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := blockCoordinate) (mode := inExpectation)
    (rate := "Constructed fixed period and expected objective factor 1/2 per actual restart")]
theorem restartedAcceleratedBlockGradient_expected_objective_halving
    [∀ i, CompleteSpace (E i)]
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ} {B μ fmin : ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (hf : ConvexOn ℝ univ f) (hB : 0 < B) (hbound : ∀ i, L i ≤ B)
    (hμ : 0 < μ) (hPL : IsPolyakLojasiewicz μ f g fmin) (hlower : ∀ x, fmin ≤ f x)
    (x₀ : PiLp 2 E) (R : ℕ) :
    let M : ℝ := Fintype.card ι
    let k := Nat.ceil (Real.sqrt (8 * M ^ 2 * (1 - M⁻¹ + B / μ))) + 1
    let ν := Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype ι).toMeasure)
    (∫ ω, (f (restartedAcceleratedBlockGradient f L g (fun _ ↦ k) x₀ ω R) - fmin) ∂ν) ≤
      (1 / 2 : ℝ) ^ R * (f x₀ - fmin) := by
  intro M k ν
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hM₁ : 1 ≤ M := by
    have hh : 1 ≤ Fintype.card ι := Fintype.card_pos
    change (1 : ℝ) ≤ (Fintype.card ι : ℝ)
    exact_mod_cast hh
  have hcoef : 0 ≤ 1 - M⁻¹ + B / μ := by
    linarith only [inv_le_one_of_one_le₀ hM₁, (div_pos hB hμ).le]
  let A := 8 * M ^ 2 * (1 - M⁻¹ + B / μ)
  have hA : 0 ≤ A := mul_nonneg (by positivity) hcoef
  have hceil : Real.sqrt A ≤ (Nat.ceil (Real.sqrt A) : ℝ) := Nat.le_ceil _
  have hden : 0 < (Nat.ceil (Real.sqrt A) : ℝ) + 2 * M := by positivity
  have hs : A ≤ ((Nat.ceil (Real.sqrt A) : ℝ) + 2 * M) ^ 2 := by
    calc
      _ = Real.sqrt A ^ 2 := (Real.sq_sqrt hA).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (hceil.trans (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ 2 * M))) 2
  apply restartedAcceleratedBlockGradient_expected_objective_le_of_fixed_period
    hF hL hLip hf hB hbound hμ hPL hlower (k := k) (by dsimp [k]; omega)
      (ζ := 1 / 2) (by norm_num) ?_ x₀ R
  have hk : k - 1 = Nat.ceil (Real.sqrt A) := Nat.add_sub_cancel _ _
  change 4 * M ^ 2 / (((k - 1 : ℕ) : ℝ) + 2 * M) ^ 2 * (1 - M⁻¹ + B / μ) ≤ 1 / 2
  rw [hk]
  have heq : 4 * M ^ 2 / ((Nat.ceil (Real.sqrt A) : ℝ) + 2 * M) ^ 2 *
      (1 - M⁻¹ + B / μ) =
        (4 * M ^ 2 * (1 - M⁻¹ + B / μ)) / ((Nat.ceil (Real.sqrt A) : ℝ) + 2 * M) ^ 2 := by
    ring
  rw [heq]
  apply (div_le_iff₀ (sq_pos_of_pos hden)).mpr
  dsimp only [A] at hs
  nlinarith only [hs]

end OptimizationDynamics
