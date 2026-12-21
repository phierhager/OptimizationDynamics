/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.Jacobian
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.InnerProductSpace.Spectrum
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Operator.SmoothGradient

/-!
# Strict-Saddle Avoidance and Perturbed Gradient Descent

This module formalizes Section 6 items `6.19` and `6.20`:

* **Strict-saddle avoidance (`6.19`, `[lee2016]`)**:
  * `gradientMap_local_diffeomorph`: for `L`-smooth `g` and step size `0 < η < 1 / L`, the
    gradient step `T x = x - η • g x` has invertible strict derivative `I - η B` everywhere.
  * `addHaar_preimage_eq_zero_of_local_diffeomorph`: inverse-function Lindelöf pullback of
    Haar-null sets through local diffeomorphisms on open sets.
  * `strictSaddle_local_stable_measure_zero`: unstable-cone invariance and McShane–Whitney
    1-Lipschitz graph reduction proving the local stable set around a strict saddle has
    Haar measure zero.
  * `strictSaddle_avoidance_ae`: the set of initial points whose gradient-descent iterates
    converge to a strict saddle has Haar measure zero.
* **Perturbed gradient descent (`6.20`, `[jin2017]`)**:
  * `pgd_large_gradient_descent`: single-step sufficient decrease `(η / 2) * ‖g x‖²` for
    `0 < η ≤ 1 / ℓ`.
  * `pgd_two_point_coupling_escape`: Jin et al. Lemma 14 two-trajectory `e₁`-coupling escape
    bound under Hessian-Lipschitzness.
  * `pgd_ball_stuck_measure_le`: Fubini slice-width volume bound
    `μ K ≤ ENNReal.ofReal (√(d + 1) * δ₀ / r) * μ (closedBall x̃ r)` for the stuck region.
  * `pgd_second_order_complexity`: polynomial descent complexity to an `(ε, √(ρ ε))`-second-order
    stationary point.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Pointwise

namespace OptimizationDynamics

section StrictSaddleAvoidance

private theorem norm_sq_sum_smul {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ E) (s : Finset ι) (c : ι → ℝ) :
    ‖∑ i ∈ s, c i • b i‖ ^ 2 = ∑ i ∈ s, c i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum]
  have hrow : ∑ j ∈ s, ⟪c i • b i, c j • b j⟫_ℝ = c i ^ 2 := by
    rw [Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        b.orthonormal.1 i, one_pow, mul_one]
      ring
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 hji.symm, mul_zero,
        mul_zero]
    · intro hni; exact False.elim (hni hi)
  exact hrow

private theorem homeomorph_tendsto_cocompact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : Tendsto e (cocompact X) (cocompact Y) := by
  intro s hs
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp hs
  refine mem_cocompact.mpr ⟨e.symm '' K, hK.image e.symm.continuous, ?_⟩
  intro x hx
  apply hKs
  intro hxK
  exact hx ⟨e x, hxK, e.left_inv x⟩

private theorem null_of_prod_null {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (ν : Measure V) [ν.IsAddHaarMeasure]
    (η : Measure (ℝ × V)) [η.IsAddHaarMeasure]
    {S : Set (ℝ × V)} (hS : ((volume : Measure ℝ).prod ν) S = 0) : η S = 0 := by
  let pmeas : Measure (ℝ × V) := (volume : Measure ℝ).prod ν
  let K₀ : TopologicalSpace.PositiveCompacts (ℝ × V) :=
    { carrier := Metric.closedBall (0 : ℝ × V) 1
      isCompact' := isCompact_closedBall _ _
      interior_nonempty' :=
        ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩ }
  have hη : η = (η K₀) • Measure.addHaarMeasure K₀ := Measure.addHaarMeasure_unique η K₀
  have hp : pmeas = (pmeas K₀) • Measure.addHaarMeasure K₀ := Measure.addHaarMeasure_unique pmeas K₀
  have hball_sub : Metric.ball (0 : ℝ) 1 ×ˢ Metric.ball (0 : V) 1 ⊆ (K₀ : Set (ℝ × V)) := by
    intro ⟨t, v⟩ ⟨ht, hv⟩
    change dist (t, v) (0, 0) ≤ 1
    exact max_le (le_of_lt ht) (le_of_lt hv)
  have hp_pos : 0 < pmeas K₀ := by
    refine lt_of_lt_of_le ?_ (measure_mono hball_sub)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      (Metric.measure_ball_pos ν 0 zero_lt_one).ne'
  have hadd0 : Measure.addHaarMeasure K₀ S = 0 := by
    have hmul : (pmeas K₀) * Measure.addHaarMeasure K₀ S = 0 := by
      have h0 : pmeas S = 0 := hS
      rwa [hp, Measure.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp hmul).resolve_left hp_pos.ne'
  rw [hη, Measure.smul_apply, smul_eq_mul, hadd0, mul_zero]

private theorem addHaar_le_mul_of_prod_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (ν : Measure V) [ν.IsAddHaarMeasure]
    (η : Measure (ℝ × V)) [η.IsAddHaarMeasure]
    {A B : Set (ℝ × V)} {α : ENNReal}
    (hle : ((volume : Measure ℝ).prod ν) A ≤ α * ((volume : Measure ℝ).prod ν) B) :
    η A ≤ α * η B := by
  let pmeas : Measure (ℝ × V) := (volume : Measure ℝ).prod ν
  let K₀ : TopologicalSpace.PositiveCompacts (ℝ × V) :=
    { carrier := Metric.closedBall (0 : ℝ × V) 1
      isCompact' := isCompact_closedBall _ _
      interior_nonempty' :=
        ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩ }
  have hη : η = (η K₀) • Measure.addHaarMeasure K₀ := Measure.addHaarMeasure_unique η K₀
  have hp : pmeas = (pmeas K₀) • Measure.addHaarMeasure K₀ := Measure.addHaarMeasure_unique pmeas K₀
  have hball_sub : Metric.ball (0 : ℝ) 1 ×ˢ Metric.ball (0 : V) 1 ⊆ (K₀ : Set (ℝ × V)) := by
    intro ⟨t, v⟩ ⟨ht, hv⟩
    change dist (t, v) (0, 0) ≤ 1
    exact max_le (le_of_lt ht) (le_of_lt hv)
  have hp_pos : 0 < pmeas K₀ := by
    refine lt_of_lt_of_le ?_ (measure_mono hball_sub)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      (Metric.measure_ball_pos ν 0 zero_lt_one).ne'
  have hp_lt : pmeas K₀ < ⊤ := by
    have hsub : (K₀ : Set (ℝ × V)) ⊆
        Metric.closedBall (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : V) 1 := by
      intro ⟨t, v⟩ h
      change dist (t, v) (0, 0) ≤ 1 at h
      exact ⟨(max_le_iff.mp h).1, (max_le_iff.mp h).2⟩
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    dsimp only [pmeas]
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (isCompact_closedBall (0 : ℝ) 1).measure_lt_top
      (isCompact_closedBall (0 : V) 1).measure_lt_top
  have hp_apply (S : Set (ℝ × V)) : pmeas S = pmeas K₀ * Measure.addHaarMeasure K₀ S := by
    conv_lhs => rw [hp, Measure.smul_apply, smul_eq_mul]
  have hη_apply (S : Set (ℝ × V)) : η S = η K₀ * Measure.addHaarMeasure K₀ S := by
    conv_lhs => rw [hη, Measure.smul_apply, smul_eq_mul]
  have hhaar_le : Measure.addHaarMeasure K₀ A ≤ α * Measure.addHaarMeasure K₀ B := by
    have hmul : pmeas K₀ * Measure.addHaarMeasure K₀ A ≤
        pmeas K₀ * (α * Measure.addHaarMeasure K₀ B) := by
      calc pmeas K₀ * Measure.addHaarMeasure K₀ A = pmeas A := (hp_apply A).symm
        _ ≤ α * pmeas B := hle
        _ = α * (pmeas K₀ * Measure.addHaarMeasure K₀ B) := by rw [hp_apply B]
        _ = pmeas K₀ * (α * Measure.addHaarMeasure K₀ B) := by rw [mul_left_comm]
    exact (ENNReal.mul_le_mul_iff_right hp_pos.ne' hp_lt.ne).mp hmul
  calc η A = η K₀ * Measure.addHaarMeasure K₀ A := hη_apply A
    _ ≤ η K₀ * (α * Measure.addHaarMeasure K₀ B) := mul_le_mul_right hhaar_le (η K₀)
    _ = α * (η K₀ * Measure.addHaarMeasure K₀ B) := mul_left_comm _ _ _
    _ = α * η B := by rw [hη_apply B]

/-- **Gradient map is a local diffeomorphism** `[lee2016]`:
for step size `0 < η < 1 / L` and a gradient map `g : E → E` with strict derivative `B` at `x`
satisfying `‖B‖ ≤ L`, the gradient descent operator `T z = z - η • g z` has invertible strict
derivative `(G : E →L[ℝ] E)` (given by `I - η B`) at `x`. -/
@[main_result, cite lee2016 "Proposition 4, gradient map is a local diffeomorphism",
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := lastIterate) (rate := "local diffeomorphism (0 < eta < 1/L)")]
theorem gradientMap_local_diffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : E → E} {B : E →L[ℝ] E} {x : E} {L η : ℝ}
    (hη : 0 < η) (hη_lt : η * L < 1) (hB : ‖B‖ ≤ L)
    (hg : HasStrictFDerivAt g B x) :
    ∃ G : E ≃L[ℝ] E,
      (G : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - η • B ∧
      HasStrictFDerivAt (fun z ↦ z - η • g z) (G : E →L[ℝ] E) x := by
  have hnorm_lt : ‖η • B‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hη.le]
    exact (mul_le_mul_of_nonneg_left hB hη.le).trans_lt hη_lt
  let u : (E →L[ℝ] E)ˣ := Units.oneSub (η • B) hnorm_lt
  let G : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit u
  refine ⟨G, ?_, ?_⟩
  · ext v
    change (u : E →L[ℝ] E) v = (ContinuousLinearMap.id ℝ E - η • B) v
    rw [Units.val_oneSub]
    rfl
  · have hsub := (hasStrictFDerivAt_id x).sub (hg.const_smul η)
    refine hsub.congr_fderiv ?_
    ext v
    change (ContinuousLinearMap.id ℝ E - η • B) v = (u : E →L[ℝ] E) v
    rw [Units.val_oneSub]
    rfl

/-- **Null-set pullback under local diffeomorphisms** `[lee2016]`:
on a finite-dimensional real normed space with a Haar measure `μ`, if `T : E → E` has an
invertible strict derivative at every point of an open set `U`, then for any `S` with `μ S = 0`,
`μ (U ∩ T ⁻¹' S) = 0`. -/
@[main_result, cite lee2016 "Proposition 4, measure-zero invariance under local diffeomorphisms",
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := lastIterate) (rate := "Haar-null pullback under local diffeomorphisms")]
theorem addHaar_preimage_eq_zero_of_local_diffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {T : E → E} {U S : Set E} (hU : IsOpen U)
    (hT : ∀ x ∈ U, ∃ G : E ≃L[ℝ] E, HasStrictFDerivAt T (G : E →L[ℝ] E) x)
    (hS : μ S = 0) :
    μ (U ∩ T ⁻¹' S) = 0 := by
  have hloc : ∀ x ∈ U, ∃ O, IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ μ (O ∩ T ⁻¹' S) = 0 := by
    intro x hx
    obtain ⟨Gx, hxT⟩ := hT x hx
    let e := hxT.toOpenPartialHomeomorph T
    let O := e.source ∩ U
    refine ⟨O, e.open_source.inter hU, ⟨hxT.mem_toOpenPartialHomeomorph_source, hx⟩,
      inter_subset_right, ?_⟩
    let V := e.target ∩ e.symm ⁻¹' U
    have hV_diff : DifferentiableOn ℝ e.symm V := by
      intro y hy
      have hy_target : y ∈ e.target := hy.1
      have hsymm_U : e.symm y ∈ U := hy.2
      obtain ⟨Gy, hyT⟩ := hT (e.symm y) hsymm_U
      have hcont : ContinuousAt e.symm y := e.continuousAt_symm hy_target
      have hright : ∀ᶠ w in 𝓝 y, T (e.symm w) = w := by
        filter_upwards [e.open_target.mem_nhds hy_target] with w hw
        have hw' := e.right_inv hw
        rwa [show (e : E → E) = T from hxT.toOpenPartialHomeomorph_coe] at hw'
      exact (HasFDerivAt.of_local_left_inverse hcont hyT.hasFDerivAt
        hright).differentiableAt.differentiableWithinAt
    let SV := S ∩ V
    have hSV_null : μ SV = 0 := measure_mono_null inter_subset_left hS
    have himg_null : μ (e.symm '' SV) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
        (hV_diff.mono inter_subset_right) hSV_null
    refine measure_mono_null (fun z hz ↦ ?_) himg_null
    have hz_e : z ∈ e.source := hz.1.1
    have hz_U : z ∈ U := hz.1.2
    have hTz_S : T z ∈ S := hz.2
    have hTz_target : T z ∈ e.target := by
      rw [← hxT.toOpenPartialHomeomorph_coe]
      exact e.map_source hz_e
    have hleft : e.symm (T z) = z := by
      have h1 := e.left_inv hz_e
      rwa [hxT.toOpenPartialHomeomorph_coe] at h1
    refine ⟨T z, ⟨hTz_S, hTz_target, ?_⟩, hleft⟩
    change e.symm (T z) ∈ U
    rwa [hleft]
  choose O hO_open hO_mem hO_sub hO_null using hloc
  have hcover : (⋃ x : U, O x.1 x.2) = U := by
    ext z
    simp only [mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨x, hx, hzO⟩ ↦ hO_sub x hx hzO, fun hz ↦ ⟨z, hz, hO_mem z hz⟩⟩
  obtain ⟨C, hC_count, hC_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : U ↦ O x.1 x.2) (fun x ↦ hO_open x.1 x.2)
  have hsub_union : U ∩ T ⁻¹' S ⊆ ⋃ x ∈ C, (O x.1 x.2 ∩ T ⁻¹' S) := by
    intro z ⟨hzU, hzS⟩
    have hz_iUnion : z ∈ ⋃ x : U, O x.1 x.2 := hcover.symm ▸ hzU
    rw [← hC_eq] at hz_iUnion
    simp only [mem_iUnion] at hz_iUnion ⊢
    obtain ⟨x, hxC, hxO⟩ := hz_iUnion
    exact ⟨x, hxC, hxO, hzS⟩
  refine measure_mono_null hsub_union ?_
  exact (measure_biUnion_null_iff hC_count).mpr fun x _ ↦ hO_null x.1 x.2

/-- **Local stable set of a strict saddle has measure zero** `[lee2016]`:
around a strict saddle point `xStar` (`g xStar = 0`, `HasStrictFDerivAt g B xStar`, `B`
symmetric with at least one negative eigenvalue `< 0` and `‖B‖ ≤ L`), for any step size
`0 < η < 1 / L` there exists `r > 0` such that the local stable set
`W_loc = {z | ∀ n, (fun x ↦ x - η • g x)^[n] z ∈ Metric.ball xStar r}` has Haar measure zero.
Proved via unstable-cone invariance and McShane–Whitney 1-Lipschitz graph extension. -/
@[main_result, cite lee2016 "Theorem 4, center-stable manifold / local stable set is Haar-null",
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := lastIterate) (rate := "local stable set measure zero")]
theorem strictSaddle_local_stable_measure_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {g : E → E} {B : E →L[ℝ] E} {xStar : E} {L η : ℝ}
    (hη : 0 < η) (hη_lt : η * L < 1)
    (hB_norm : ‖B‖ ≤ L) (hB_sym : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hg : HasStrictFDerivAt g B xStar)
    (hsaddle : ∃ v : E, v ≠ 0 ∧ ⟪B v, v⟫_ℝ < 0) :
    ∃ r > 0, μ {z | ∀ n : ℕ, (fun x ↦ x - η • g x)^[n] z ∈ Metric.ball xStar r} = 0 := by
  let d : ℕ := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := hB_sym.eigenvectorBasis rfl
  let lam : Fin d → ℝ := fun i ↦ hB_sym.eigenvalues rfl i
  have heig (i : Fin d) : B (b i) = lam i • b i :=
    (hB_sym.hasEigenvector_eigenvectorBasis rfl i).apply_eq_smul
  have hlam_bd (i : Fin d) : |lam i| ≤ L := by
    have hb_norm : ‖b i‖ = 1 := b.orthonormal.1 i
    have h1 : |lam i| = ‖B (b i)‖ := by
      rw [heig i, norm_smul, Real.norm_eq_abs, hb_norm, mul_one]
    rw [h1]
    calc ‖B (b i)‖ ≤ ‖B‖ * ‖b i‖ := B.le_opNorm _
      _ = ‖B‖ := by rw [hb_norm, mul_one]
      _ ≤ L := hB_norm
  have hex_neg : ∃ i₀ : Fin d, lam i₀ < 0 := by
    obtain ⟨v, hv0, hv_neg⟩ := hsaddle
    have hdecomp : ⟪B v, v⟫_ℝ = ∑ i : Fin d, lam i * ⟪b i, v⟫_ℝ ^ 2 := by
      have hv_sum : ∑ i : Fin d, ⟪b i, v⟫_ℝ • b i = v := b.sum_repr' v
      have hBv : B v = ∑ i : Fin d, (lam i * ⟪b i, v⟫_ℝ) • b i := by
        conv_lhs => rw [← hv_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, heig i, smul_smul, mul_comm]
      rw [hBv, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, real_inner_comm]
      ring
    by_contra hno
    push Not at hno
    have hnn : 0 ≤ ∑ i : Fin d, lam i * ⟪b i, v⟫_ℝ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hno i) (sq_nonneg _)
    linarith
  obtain ⟨i₀, hi₀_neg⟩ := hex_neg
  let negIdx : Finset (Fin d) := Finset.univ.filter (fun i ↦ lam i < 0)
  have hneg_ne : negIdx.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_neg⟩⟩
  let γ : ℝ := negIdx.inf' hneg_ne (fun i ↦ -lam i)
  have hγ_pos : 0 < γ := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact neg_pos.mpr (Finset.mem_filter.mp hi).2
  have hγ_le : ∀ i ∈ negIdx, γ ≤ -lam i := fun i hi ↦ Finset.inf'_le (f := fun j ↦ -lam j) hi
  let T : E → E := fun x ↦ x - η • g x
  let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - η • B
  have hTA : HasStrictFDerivAt T A xStar := (hasStrictFDerivAt_id xStar).sub (hg.const_smul η)
  let ε : ℝ := (η * γ) / 4
  have hε_pos : 0 < ε := by positivity
  obtain ⟨r, hr_pos, hr_lip⟩ :
      ∃ r > 0, ∀ x ∈ Metric.ball xStar r, ∀ y ∈ Metric.ball xStar r,
        ‖(T x - T y) - A (x - y)‖ ≤ ε * ‖x - y‖ := by
    have hev : ∀ᶠ p : E × E in 𝓝 (xStar, xStar),
        ‖T p.1 - T p.2 - A (p.1 - p.2)‖ ≤ ε * ‖p.1 - p.2‖ :=
      hTA.isLittleO.bound hε_pos
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ, hδ_pos, fun x hx y hy ↦ ?_⟩
    have hpair : dist (x, y) (xStar, xStar) < δ :=
      max_lt (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy)
    exact hδ hpair
  let Pp : E → E := fun z ↦ ∑ i ∈ negIdx, ⟪b i, z⟫_ℝ • b i
  let Pcs : E → E := fun z ↦ ∑ i ∈ Finset.univ \ negIdx, ⟪b i, z⟫_ℝ • b i
  have hsplit (z : E) : Pp z + Pcs z = z := by
    dsimp only [Pp, Pcs]
    rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _), b.sum_repr' z]
  have hnorm_sq (z : E) : ‖z‖ ^ 2 = ‖Pp z‖ ^ 2 + ‖Pcs z‖ ^ 2 := by
    have horth : ⟪Pp z, Pcs z⟫_ℝ = 0 := by
      dsimp only [Pp, Pcs]
      rw [sum_inner]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      have hij : i ≠ j := fun h ↦ by
        subst h
        exact (Finset.mem_sdiff.mp hj).2 hi
      rw [b.orthonormal.2 hij, mul_zero, mul_zero]
    have h1 : ‖Pp z + Pcs z‖ ^ 2 = ‖Pp z‖ ^ 2 + ‖Pcs z‖ ^ 2 := by
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    rwa [hsplit z] at h1
  have hPp_sq (z : E) : ‖Pp z‖ ^ 2 = ∑ i ∈ negIdx, ⟪b i, z⟫_ℝ ^ 2 :=
    norm_sq_sum_smul b negIdx (fun i ↦ ⟪b i, z⟫_ℝ)
  have hPcs_sq (z : E) : ‖Pcs z‖ ^ 2 = ∑ i ∈ Finset.univ \ negIdx, ⟪b i, z⟫_ℝ ^ 2 :=
    norm_sq_sum_smul b (Finset.univ \ negIdx) (fun i ↦ ⟪b i, z⟫_ℝ)
  have hA_b (i : Fin d) : A (b i) = (1 - η * lam i) • b i := by
    dsimp only [A]
    rw [sub_apply, ContinuousLinearMap.id_apply, smul_apply, heig i, smul_smul, sub_smul, one_smul]
  have hA_Pp (z : E) : Pp (A z) = A (Pp z) := by
    have hsymA (u v : E) : ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ := by
      have hsymB : ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ := hB_sym u v
      dsimp only [A]
      rw [sub_apply, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
        smul_apply, smul_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hsymB]
    have hcoord (i : Fin d) : ⟪b i, A z⟫_ℝ = (1 - η * lam i) * ⟪b i, z⟫_ℝ := by
      rw [← hsymA (b i) z, hA_b i, real_inner_smul_left]
    dsimp only [Pp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hA_b i, smul_smul, hcoord i]
    congr 1
    ring
  have hA_Pcs (z : E) : Pcs (A z) = A (Pcs z) := by
    have h1 := hsplit (A z)
    have h2 : A (Pp z) + A (Pcs z) = A z := by rw [← map_add, hsplit z]
    rw [hA_Pp z] at h1
    exact add_left_cancel (h1.trans h2.symm)
  have hPp_exp (z : E) : (1 + η * γ) * ‖Pp z‖ ≤ ‖A (Pp z)‖ := by
    rw [← sq_le_sq₀ (mul_nonneg (by positivity) (norm_nonneg _)) (norm_nonneg _), mul_pow,
      hPp_sq]
    have hnorm_sq_sum : ‖A (Pp z)‖ ^ 2 =
        ∑ i ∈ negIdx, ((1 - η * lam i) * ⟪b i, z⟫_ℝ) ^ 2 := by
      have hsum : A (Pp z) = ∑ i ∈ negIdx, ((1 - η * lam i) * ⟪b i, z⟫_ℝ) • b i := by
        dsimp only [Pp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, hA_b i, smul_smul, mul_comm]
      rw [hsum, norm_sq_sum_smul]
    rw [hnorm_sq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hle : 1 + η * γ ≤ 1 - η * lam i := by
      have := hγ_le i hi
      nlinarith
    have hmul_sq : (1 + η * γ) ^ 2 ≤ (1 - η * lam i) ^ 2 := by nlinarith [mul_pos hη hγ_pos]
    calc (1 + η * γ) ^ 2 * ⟪b i, z⟫_ℝ ^ 2
        ≤ (1 - η * lam i) ^ 2 * ⟪b i, z⟫_ℝ ^ 2 :=
          mul_le_mul_of_nonneg_right hmul_sq (sq_nonneg _)
      _ = ((1 - η * lam i) * ⟪b i, z⟫_ℝ) ^ 2 := by ring
  have hPcs_con (z : E) : ‖A (Pcs z)‖ ≤ ‖Pcs z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hPcs_sq]
    have hAPcs :
        ‖A (Pcs z)‖ ^ 2 = ∑ i ∈ Finset.univ \ negIdx, ((1 - η * lam i) * ⟪b i, z⟫_ℝ) ^ 2 := by
      have hsum : A (Pcs z) = ∑ i ∈ Finset.univ \ negIdx, ((1 - η * lam i) * ⟪b i, z⟫_ℝ) • b i := by
        dsimp only [Pcs]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, hA_b i, smul_smul, mul_comm]
      rw [hsum, norm_sq_sum_smul]
    rw [hAPcs]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hlam_nn : 0 ≤ lam i := by
      by_contra hneg
      push Not at hneg
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩)
    have hlam_le_L : lam i ≤ L := (abs_le.mp (hlam_bd i)).2
    have h1m0 : 0 ≤ 1 - η * lam i := by
      have : η * lam i ≤ η * L := mul_le_mul_of_nonneg_left hlam_le_L hη.le
      linarith
    have h1m1 : 1 - η * lam i ≤ 1 := by
      have : 0 ≤ η * lam i := mul_nonneg hη.le hlam_nn
      linarith
    have hsq : (1 - η * lam i) ^ 2 ≤ 1 := by nlinarith
    calc ((1 - η * lam i) * ⟪b i, z⟫_ℝ) ^ 2
        = (1 - η * lam i) ^ 2 * ⟪b i, z⟫_ℝ ^ 2 := by ring
      _ ≤ 1 * ⟪b i, z⟫_ℝ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = ⟪b i, z⟫_ℝ ^ 2 := one_mul _
  have hPp_le_norm (z : E) : ‖Pp z‖ ≤ ‖z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm_sq z]
    linarith [sq_nonneg ‖Pcs z‖]
  have hPcs_le_norm (z : E) : ‖Pcs z‖ ≤ ‖z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm_sq z]
    linarith [sq_nonneg ‖Pp z‖]
  have hPp_sub (u v : E) : Pp (u - v) = Pp u - Pp v := by
    dsimp only [Pp]
    simp only [inner_sub_right, sub_smul, Finset.sum_sub_distrib]
  have hPcs_sub (u v : E) : Pcs (u - v) = Pcs u - Pcs v := by
    dsimp only [Pcs]
    simp only [inner_sub_right, sub_smul, Finset.sum_sub_distrib]
  have hcone_step : ∀ x y : E, x ∈ Metric.ball xStar r → y ∈ Metric.ball xStar r →
      ‖Pcs (x - y)‖ ≤ ‖Pp (x - y)‖ →
      ‖Pcs (T x - T y)‖ ≤ ‖Pp (T x - T y)‖ ∧
        (1 + (η * γ) / 2) * ‖Pp (x - y)‖ ≤ ‖Pp (T x - T y)‖ := by
    intro x y hx hy hcone
    set z := x - y
    set R := (T x - T y) - A z
    have hnorm_z : ‖z‖ ≤ 2 * ‖Pp z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hnorm_sq z, mul_pow]
      nlinarith [sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hcone, sq_nonneg ‖Pp z‖]
    have hR_le : ‖R‖ ≤ ((η * γ) / 2) * ‖Pp z‖ := by
      calc ‖R‖ ≤ ε * ‖z‖ := hr_lip x hx y hy
        _ ≤ ε * (2 * ‖Pp z‖) := mul_le_mul_of_nonneg_left hnorm_z hε_pos.le
        _ = ((η * γ) / 2) * ‖Pp z‖ := by dsimp only [ε]; ring
    have hT_eq : T x - T y = A z + R := by dsimp only [R]; abel
    have hPp_T : Pp (T x - T y) = A (Pp z) + Pp R := by
      have : Pp (A z + R) = Pp (A z) + Pp R := by
        dsimp only [Pp]
        simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
      rw [hT_eq, this, hA_Pp z]
    have hPcs_T : Pcs (T x - T y) = A (Pcs z) + Pcs R := by
      have : Pcs (A z + R) = Pcs (A z) + Pcs R := by
        dsimp only [Pcs]
        simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
      rw [hT_eq, this, hA_Pcs z]
    have hlow : (1 + (η * γ) / 2) * ‖Pp z‖ ≤ ‖Pp (T x - T y)‖ := by
      have htri : ‖A (Pp z)‖ ≤ ‖Pp (T x - T y)‖ + ‖Pp R‖ := by
        rw [hPp_T]
        have := norm_add_le (A (Pp z) + Pp R) (-Pp R)
        simpa [add_assoc, norm_neg] using this
      have hPpR : ‖Pp R‖ ≤ ((η * γ) / 2) * ‖Pp z‖ := (hPp_le_norm R).trans hR_le
      linarith [hPp_exp z]
    have hhigh : ‖Pcs (T x - T y)‖ ≤ (1 + (η * γ) / 2) * ‖Pp z‖ := by
      rw [hPcs_T]
      have htri := norm_add_le (A (Pcs z)) (Pcs R)
      have hPcsR : ‖Pcs R‖ ≤ ((η * γ) / 2) * ‖Pp z‖ := (hPcs_le_norm R).trans hR_le
      linarith [hPcs_con z]
    exact ⟨hhigh.trans hlow, hlow⟩
  let W_loc : Set E := {z | ∀ n : ℕ, T^[n] z ∈ Metric.ball xStar r}
  have hW_lip : ∀ x ∈ W_loc, ∀ y ∈ W_loc, ‖Pp (x - y)‖ ≤ ‖Pcs (x - y)‖ := by
    intro x hx y hy
    by_contra hlt
    push Not at hlt
    have hcone_n : ∀ n : ℕ,
        ‖Pcs (T^[n] x - T^[n] y)‖ ≤ ‖Pp (T^[n] x - T^[n] y)‖ ∧
          (1 + (η * γ) / 2) ^ n * ‖Pp (x - y)‖ ≤ ‖Pp (T^[n] x - T^[n] y)‖ := by
      intro n
      induction n with
      | zero => simp [hlt.le]
      | succ k ih =>
        obtain ⟨hk_cone, hk_grow⟩ := ih
        have hstep := hcone_step (T^[k] x) (T^[k] y) (hx k) (hy k) hk_cone
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        refine ⟨hstep.1, ?_⟩
        calc (1 + (η * γ) / 2) ^ (k + 1) * ‖Pp (x - y)‖
            = (1 + (η * γ) / 2) * ((1 + (η * γ) / 2) ^ k * ‖Pp (x - y)‖) := by ring
          _ ≤ (1 + (η * γ) / 2) * ‖Pp (T^[k] x - T^[k] y)‖ :=
              mul_le_mul_of_nonneg_left hk_grow (by positivity)
          _ ≤ ‖Pp (T (T^[k] x) - T (T^[k] y))‖ := hstep.2
    have hPp_pos : 0 < ‖Pp (x - y)‖ := lt_of_le_of_lt (norm_nonneg _) hlt
    have hgrow : ∀ n : ℕ, (1 + (η * γ) / 2) ^ n * ‖Pp (x - y)‖ ≤ 2 * r := fun n ↦ by
      calc (1 + (η * γ) / 2) ^ n * ‖Pp (x - y)‖
          ≤ ‖Pp (T^[n] x - T^[n] y)‖ := (hcone_n n).2
        _ ≤ ‖T^[n] x - T^[n] y‖ := hPp_le_norm _
        _ ≤ ‖T^[n] x - xStar‖ + ‖T^[n] y - xStar‖ := by
            rw [show T^[n] x - T^[n] y = (T^[n] x - xStar) - (T^[n] y - xStar) by abel]
            exact norm_sub_le _ _
        _ ≤ r + r := by
            have h1 := Metric.mem_ball.mp (hx n)
            have h2 := Metric.mem_ball.mp (hy n)
            rw [dist_eq_norm] at h1 h2
            exact add_le_add h1.le h2.le
        _ = 2 * r := by ring
    have hgt1 : 1 < 1 + (η * γ) / 2 := by
      have : 0 < (η * γ) / 2 := by positivity
      linarith
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((2 * r) / ‖Pp (x - y)‖) hgt1
    have h1 := hgrow N
    have h2 : 2 * r < (1 + (η * γ) / 2) ^ N * ‖Pp (x - y)‖ := (div_lt_iff₀ hPp_pos).mp hN
    linarith
  refine ⟨r, hr_pos, ?_⟩
  by_cases hW_empty : ¬W_loc.Nonempty
  · change μ W_loc = 0
    rw [Set.not_nonempty_iff_eq_empty.mp hW_empty, measure_empty]
  · obtain ⟨z₀, hz₀⟩ := not_not.mp hW_empty
    let J := {j : Fin d // j ≠ i₀}
    let V := J → ℝ
    let coords : E ≃L[ℝ] (ℝ × V) :=
      { toFun := fun x ↦ (⟪b i₀, x⟫_ℝ, fun j ↦ ⟪b j.1, x⟫_ℝ)
        map_add' := fun x y ↦ by
          apply Prod.ext
          · exact inner_add_right _ _ _
          · ext j; exact inner_add_right _ _ _
        map_smul' := fun c x ↦ by
          apply Prod.ext
          · exact real_inner_smul_right _ _ _
          · ext j; exact real_inner_smul_right _ _ _
        invFun := fun p ↦ p.1 • b i₀ + ∑ j : J, p.2 j • b j.1
        left_inv := fun x ↦ by
          dsimp only
          have hsplit_i₀ :
              ⟪b i₀, x⟫_ℝ • b i₀ + ∑ j : J, ⟪b j.1, x⟫_ℝ • b j.1 =
                ∑ i : Fin d, ⟪b i, x⟫_ℝ • b i := by
            have heq : ∑ j : J, ⟪b j.1, x⟫_ℝ • b j.1 =
                ∑ i ∈ Finset.univ.erase i₀, ⟪b i, x⟫_ℝ • b i := by
              rw [← Finset.sum_subtype (Finset.univ.erase i₀) (p := fun i ↦ i ≠ i₀)
                (fun i ↦ by simp) (fun i ↦ ⟪b i, x⟫_ℝ • b i)]
            rw [heq, Finset.add_sum_erase Finset.univ (fun i ↦ ⟪b i, x⟫_ℝ • b i)
              (Finset.mem_univ i₀)]
          rw [hsplit_i₀, b.sum_repr' x]
        right_inv := fun ⟨t, w⟩ ↦ by
          apply Prod.ext
          · simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
              b.orthonormal.1 i₀, one_pow, mul_one, inner_sum]
            have h0 : ∑ k : J, w k * ⟪b i₀, b k.1⟫_ℝ = 0 :=
              Finset.sum_eq_zero fun k _ ↦ by rw [b.orthonormal.2 k.2.symm, mul_zero]
            linarith
          · ext j
            simp only [inner_add_right, real_inner_smul_right, b.orthonormal.2 j.2, mul_zero,
              zero_add, inner_sum]
            have hsum_j : ∑ k : J, w k * ⟪b j.1, b k.1⟫_ℝ = w j := by
              rw [Finset.sum_eq_single j]
              · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j.1, one_pow, mul_one]
              · intro k _ hkj
                rw [b.orthonormal.2 (fun h ↦ hkj (Subtype.ext h.symm)), mul_zero]
              · intro h; exact False.elim (h (Finset.mem_univ j))
            exact hsum_j
        continuous_toFun := by
          refine Continuous.prodMk ((innerSL ℝ (b i₀)).continuous) ?_
          exact continuous_pi fun j ↦ (innerSL ℝ (b j.1)).continuous
        continuous_invFun := by
          refine Continuous.add (continuous_fst.smul continuous_const) ?_
          exact continuous_finsetSum Finset.univ fun j _ ↦
            ((continuous_apply j).comp continuous_snd).smul continuous_const }
    let π : E → V := fun x j ↦ ⟪b j.1, x⟫_ℝ
    let K_lip : ℝ := √(d : ℝ)
    have hK_nn : 0 ≤ K_lip := Real.sqrt_nonneg _
    have hcoord_lip : ∀ x ∈ W_loc, ∀ y ∈ W_loc,
        |⟪b i₀, x⟫_ℝ - ⟪b i₀, y⟫_ℝ| ≤ K_lip * ‖π x - π y‖ := by
      intro x hx y hy
      have hi₀_mem : i₀ ∈ negIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_neg⟩
      have hlhs : |⟪b i₀, x⟫_ℝ - ⟪b i₀, y⟫_ℝ| ≤ ‖Pp (x - y)‖ := by
        rw [← inner_sub_right, ← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, hPp_sq (x - y)]
        exact Finset.single_le_sum (f := fun i ↦ ⟪b i, x - y⟫_ℝ ^ 2)
          (fun _ _ ↦ sq_nonneg _) hi₀_mem
      have hrhs : ‖Pcs (x - y)‖ ≤ K_lip * ‖π x - π y‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg d), hPcs_sq (x - y)]
        have hsum_le : ∑ i ∈ Finset.univ \ negIdx, ⟪b i, x - y⟫_ℝ ^ 2 ≤
            (Finset.univ \ negIdx).card • ‖π x - π y‖ ^ 2 := by
          refine Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ ?_
          have hne : i ≠ i₀ := fun h ↦ (Finset.mem_sdiff.mp hi).2 (h ▸ hi₀_mem)
          have hmem : |⟪b i, x - y⟫_ℝ| ≤ ‖π x - π y‖ := by
            have heq : ‖(π x - π y) ⟨i, hne⟩‖ = |⟪b i, x - y⟫_ℝ| := by
              change ‖π x ⟨i, hne⟩ - π y ⟨i, hne⟩‖ = _
              simp only [π, Real.norm_eq_abs, inner_sub_right]
            rw [← heq]
            exact norm_le_pi_norm (π x - π y) ⟨i, hne⟩
          rw [← sq_abs ⟪b i, x - y⟫_ℝ]
          exact pow_le_pow_left₀ (abs_nonneg _) hmem 2
        refine hsum_le.trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr ((Finset.card_le_univ _).trans (by rw [Fintype.card_fin])))
          (sq_nonneg _)
      exact hlhs.trans ((hW_lip x hx y hy).trans hrhs)
    let φ : V → ℝ := fun w ↦ ⨅ z : W_loc, (⟪b i₀, z.1⟫_ℝ + K_lip * ‖π z.1 - w‖)
    have hbdd : ∀ w : V,
        BddBelow (Set.range fun z : W_loc ↦ ⟪b i₀, z.1⟫_ℝ + K_lip * ‖π z.1 - w‖) := by
      intro w
      refine ⟨⟪b i₀, z₀⟫_ℝ - K_lip * ‖π z₀ - w‖, ?_⟩
      rintro _ ⟨z, rfl⟩
      have h1 := abs_le.mp (hcoord_lip z₀ hz₀ z.1 z.2)
      have htri : ‖π z₀ - π z.1‖ ≤ ‖π z₀ - w‖ + ‖π z.1 - w‖ := by
        rw [show π z₀ - π z.1 = (π z₀ - w) - (π z.1 - w) by abel]
        exact norm_sub_le _ _
      nlinarith [h1.1]
    have : Nonempty W_loc := ⟨⟨z₀, hz₀⟩⟩
    have hφ_lip : ∀ w₁ w₂ : V, |φ w₁ - φ w₂| ≤ K_lip * ‖w₁ - w₂‖ := by
      intro w₁ w₂
      have hstep : ∀ u₁ u₂ : V, φ u₁ - φ u₂ ≤ K_lip * ‖u₁ - u₂‖ := by
        intro u₁ u₂
        have hle : ∀ z : W_loc,
            φ u₁ ≤ (⟪b i₀, z.1⟫_ℝ + K_lip * ‖π z.1 - u₂‖) + K_lip * ‖u₁ - u₂‖ := by
          intro z
          have h1 : φ u₁ ≤ ⟪b i₀, z.1⟫_ℝ + K_lip * ‖π z.1 - u₁‖ := ciInf_le (hbdd u₁) z
          have htri : ‖π z.1 - u₁‖ ≤ ‖π z.1 - u₂‖ + ‖u₁ - u₂‖ := by
            rw [show π z.1 - u₁ = (π z.1 - u₂) - (u₁ - u₂) by abel]
            exact norm_sub_le _ _
          nlinarith
        have hci : φ u₁ - K_lip * ‖u₁ - u₂‖ ≤ φ u₂ :=
          le_ciInf fun z ↦ sub_le_iff_le_add.mpr (hle z)
        linarith
      exact abs_sub_le_iff.mpr ⟨hstep w₁ w₂, by rw [norm_sub_rev]; exact hstep w₂ w₁⟩
    have hφ_cont : Continuous φ := by
      rw [Metric.continuous_iff]
      intro w ε hε
      refine ⟨ε / (K_lip + 1), div_pos hε (by positivity), fun w' hw' ↦ ?_⟩
      rw [Real.dist_eq]
      calc |φ w' - φ w| ≤ K_lip * ‖w' - w‖ := hφ_lip w' w
        _ ≤ (K_lip + 1) * dist w' w := by
            rw [dist_eq_norm]
            exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (K_lip + 1) * (ε / (K_lip + 1)) := by gcongr
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have hW_graph : ∀ x ∈ W_loc, ⟪b i₀, x⟫_ℝ = φ (π x) := by
      intro x hx
      apply le_antisymm
      · refine le_ciInf fun z ↦ ?_
        have h1 := (abs_le.mp (hcoord_lip x hx z.1 z.2)).2
        rw [norm_sub_rev] at h1
        linarith
      · dsimp only [φ]
        exact (ciInf_le (hbdd (π x)) ⟨x, hx⟩).trans_eq (by simp)
    let _instM : MeasurableSpace V := borel V
    have _instB : BorelSpace V := ⟨rfl⟩
    let ν : Measure V := Measure.addHaar
    let ηmeas : Measure (ℝ × V) := Measure.map coords μ
    have hη_haar : ηmeas.IsAddHaarMeasure :=
      Measure.isAddHaarMeasure_map μ coords.toAddMonoidHom coords.continuous
        coords.surjective (homeomorph_tendsto_cocompact coords.toHomeomorph)
    let S_graph : Set (ℝ × V) := {p | p.1 = φ p.2}
    have hS_closed : IsClosed S_graph :=
      isClosed_eq continuous_fst (hφ_cont.comp continuous_snd)
    have hS_meas : MeasurableSet S_graph := hS_closed.measurableSet
    have hp_null : ((volume : Measure ℝ).prod ν) S_graph = 0 := by
      rw [Measure.prod_apply_symm hS_meas]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun w ↦ ?_)
      have hfib : (fun t : ℝ ↦ (t, w)) ⁻¹' S_graph = {φ w} := by
        ext t
        rfl
      simp [hfib, measure_singleton]
    have hη_null : ηmeas S_graph = 0 := null_of_prod_null ν ηmeas hp_null
    have hpre_null : μ (coords ⁻¹' S_graph) = 0 := by
      dsimp only [ηmeas] at hη_null
      rwa [Measure.map_apply coords.continuous.measurable hS_meas] at hη_null
    refine measure_mono_null (fun x hx ↦ ?_) hpre_null
    exact hW_graph x hx

/-- **Global strict-saddle avoidance almost everywhere** `[lee2016]`:
if `g : E → E` has strict derivative `B x` with `‖B x‖ ≤ L` everywhere, `0 < η < 1 / L`, and
`xStar` is a strict saddle (`HasStrictFDerivAt g (B xStar) xStar`, `B xStar` symmetric with a
negative eigenvalue `< 0`), then the set of initial points converging to `xStar` under gradient
descent `x ↦ x - η • g x` has Haar measure zero. -/
@[main_result, cite lee2016 "Theorem 4, gradient descent avoids strict saddles a.e.",
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := lastIterate) (rate := "Haar-null convergent initializations to strict saddles")]
theorem strictSaddle_avoidance_ae
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {g : E → E} {B : E → E →L[ℝ] E} {xStar : E} {L η : ℝ}
    (hη : 0 < η) (hη_lt : η * L < 1)
    (hB_norm : ∀ x, ‖B x‖ ≤ L)
    (hg : ∀ x, HasStrictFDerivAt g (B x) x)
    (hB_sym : (B xStar : E →ₗ[ℝ] E).IsSymmetric)
    (hsaddle : ∃ v : E, v ≠ 0 ∧ ⟪B xStar v, v⟫_ℝ < 0) :
    μ {x : E | Tendsto (fun n : ℕ ↦ (fun z ↦ z - η • g z)^[n] x) atTop (𝓝 xStar)} = 0 := by
  let T : E → E := fun z ↦ z - η • g z
  obtain ⟨r, hr_pos, hr_null⟩ := strictSaddle_local_stable_measure_zero μ hη hη_lt
    (hB_norm xStar) hB_sym (hg xStar) hsaddle
  let W_loc : Set E := {z | ∀ n : ℕ, T^[n] z ∈ Metric.ball xStar r}
  have hT_loc : ∀ x ∈ (univ : Set E), ∃ G : E ≃L[ℝ] E, HasStrictFDerivAt T (G : E →L[ℝ] E) x := by
    intro x _
    obtain ⟨G, _, hG⟩ := gradientMap_local_diffeomorph hη hη_lt (hB_norm x) (hg x)
    exact ⟨G, hG⟩
  have hiter_null : ∀ N : ℕ, μ (T^[N] ⁻¹' W_loc) = 0 := by
    intro N
    induction N with
    | zero => simpa [W_loc] using hr_null
    | succ k ih =>
      have h1 : T^[k + 1] ⁻¹' W_loc = T ⁻¹' (T^[k] ⁻¹' W_loc) := by
        ext x
        simp
      rw [h1]
      have hpre := addHaar_preimage_eq_zero_of_local_diffeomorph μ isOpen_univ hT_loc ih
      simpa using hpre
  have hsub :
      {x : E | Tendsto (fun n : ℕ ↦ T^[n] x) atTop (𝓝 xStar)} ⊆ ⋃ N : ℕ, T^[N] ⁻¹' W_loc := by
    intro x hx
    change Tendsto (fun n : ℕ ↦ T^[n] x) atTop (𝓝 xStar) at hx
    rw [Metric.tendsto_atTop] at hx
    obtain ⟨N, hN⟩ := hx r hr_pos
    refine mem_iUnion.mpr ⟨N, fun n ↦ ?_⟩
    rw [← Function.iterate_add_apply]
    exact hN (n + N) (Nat.le_add_left N n)
  exact measure_mono_null hsub (measure_iUnion_null hiter_null)

end StrictSaddleAvoidance

section PerturbedGradientDescent

/-- **Gradient descent step sufficient decrease** `[jin2017]`:
for `L`-gradient-Lipschitz `f` (`L > 0`) and step size `0 < η ≤ 1 / L`, one gradient step
reduces `f` by at least `(η / 2) * ‖g x‖ ^ 2`. -/
@[main_result, cite jin2017 "Lemma 12, gradient descent step sufficient decrease",
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := lastIterate) (rate := "step decrease (eta/2) ||g(x)||^2")]
theorem pgd_large_gradient_descent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} {L η : ℝ}
    (hL : 0 < L) (hη : 0 < η) (hη_le : η * L ≤ 1)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hLip : LipschitzWith (Real.toNNReal L) g) (x : E) :
    f (x - η • g x) ≤ f x - (η / 2) * ‖g x‖ ^ 2 := by
  have hF : ∀ z ∈ (univ : Set E), HasFDerivAt f (innerSL ℝ (g z)) z := fun z _ ↦ hf z
  have hLF : LipschitzOnWith (Real.toNNReal L) (fun z ↦ innerSL ℝ (g z)) univ := by
    intro u _ v _
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL.le, ← map_sub]
    have hnorm : ‖innerSL ℝ (g u - g v)‖ ≤ ‖g u - g v‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
        rw [innerSL_apply_apply, Real.norm_eq_abs]
        exact abs_real_inner_le_norm _ _
    have hlip_uv : ‖g u - g v‖ ≤ L * ‖u - v‖ := by
      have h1 := hLip.dist_le_mul u v
      rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL.le] at h1
    exact hnorm.trans hlip_uv
  have hdesc := descentLemma_fderiv convex_univ (mem_univ x) (mem_univ (x - η • g x)) hF hLF
  have hsub : (x - η • g x) - x = -(η • g x) := by abel
  rw [hsub, innerSL_apply_apply, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg hη.le, Real.coe_toNNReal L hL.le] at hdesc
  have hLη : (L * (η * ‖g x‖) ^ 2) / 2 ≤ (η / 2) * ‖g x‖ ^ 2 := by
    calc (L * (η * ‖g x‖) ^ 2) / 2
        = ((η * L) * η / 2) * ‖g x‖ ^ 2 := by ring
      _ ≤ (1 * η / 2) * ‖g x‖ ^ 2 := by gcongr
      _ = (η / 2) * ‖g x‖ ^ 2 := by ring
  linarith

/-- **Two-point coupling escape bound** `[jin2017]`:
suppose two gradient-descent trajectories `u, w` start separated along the minimum-eigenvalue unit
eigenvector `e₁` of `B xTilde` (`u 0 - w 0 = δ • e₁`, `B xTilde e₁ = (-γ) • e₁`, `γ > 0`,
`∀ z, (-γ) * ‖z‖² ≤ ⟪B xTilde z, z⟫`), with `‖B xTilde‖ ≤ L`, `0 < η ≤ 1 / L`, and `ρ`-Lipschitz
Hessian around `xTilde`. If `4 * T * η * ρ * S ≤ 1` and `4 * S < (1 + η * γ) ^ T * δ`, then at
least one trajectory escapes `closedBall xTilde S` within `T` steps. -/
@[main_result, cite jin2017 "Lemma 14, two-point coupling escape along negative curvature",
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := lastIterate) (rate := "exponential coupling escape within T steps")]
theorem pgd_two_point_coupling_escape
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → E} {B : E → E →L[ℝ] E} {xTilde e₁ : E} {u w : ℕ → E}
    {L ρ γ δ η S : ℝ} {T : ℕ}
    (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hδ : 0 < δ) (hη : 0 < η) (hS : 0 < S)
    (hη_le : η * L ≤ 1)
    (he₁_norm : ‖e₁‖ = 1)
    (hstep_u : ∀ t < T, u (t + 1) = u t - η • g (u t))
    (hstep_w : ∀ t < T, w (t + 1) = w t - η • g (w t))
    (hinit : u 0 - w 0 = δ • e₁)
    (hB_deriv : ∀ z, HasFDerivAt g (B z) z)
    (hB_lip : ∀ z, ‖B z - B xTilde‖ ≤ ρ * ‖z - xTilde‖)
    (hB_norm : ‖B xTilde‖ ≤ L)
    (hB_sym : (B xTilde : E →ₗ[ℝ] E).IsSymmetric)
    (hB_eig : B xTilde e₁ = (-γ) • e₁)
    (hB_min : ∀ z, (-γ) * ‖z‖ ^ 2 ≤ ⟪B xTilde z, z⟫_ℝ)
    (hsmall : 4 * (T : ℝ) * η * ρ * S ≤ 1)
    (hesc : 4 * S < (1 + η * γ) ^ T * δ) :
    ∃ t ≤ T, S < ‖u t - xTilde‖ ∨ S < ‖w t - xTilde‖ := by
  by_contra hno
  push Not at hno
  let H : E →L[ℝ] E := B xTilde
  let M : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - η • H
  have hM_sym : ∀ a b : E, ⟪M a, b⟫_ℝ = ⟪a, M b⟫_ℝ := fun a b ↦ by
    have hsymH : ⟪H a, b⟫_ℝ = ⟪a, H b⟫_ℝ := hB_sym a b
    dsimp only [M]
    rw [sub_apply, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
      smul_apply, smul_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hsymH]
  have hMw_eq : ∀ w : E, ⟪M w, w⟫_ℝ = ‖w‖ ^ 2 - η * ⟪H w, w⟫_ℝ := fun w ↦ by
    dsimp only [M]
    rw [sub_apply, ContinuousLinearMap.id_apply, smul_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hM_quad_nn : ∀ w : E, 0 ≤ ⟪M w, w⟫_ℝ := fun w ↦ by
    have hHw : ⟪H w, w⟫_ℝ ≤ L * ‖w‖ ^ 2 := by
      calc ⟪H w, w⟫_ℝ ≤ ‖H w‖ * ‖w‖ := real_inner_le_norm _ _
        _ ≤ (L * ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right
            ((H.le_opNorm w).trans (mul_le_mul_of_nonneg_right hB_norm (norm_nonneg w)))
            (norm_nonneg w)
        _ = L * ‖w‖ ^ 2 := by ring
    nlinarith [hMw_eq w, sq_nonneg ‖w‖]
  have hM_quad_hi : ∀ w : E, ⟪M w, w⟫_ℝ ≤ (1 + η * γ) * ‖w‖ ^ 2 := fun w ↦ by
    nlinarith [hMw_eq w, hB_min w]
  have hM_op : ∀ z : E, ‖M z‖ ≤ (1 + η * γ) * ‖z‖ := by
    intro z
    by_cases hMz0 : M z = 0
    · rw [hMz0, norm_zero]; positivity
    · have hMz_sq_pos : 0 < ‖M z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hMz0)
      set b : ℝ := ⟪M (M z), M z⟫_ℝ
      have hb_nn : 0 ≤ b := hM_quad_nn (M z)
      have hquad_t : ∀ t : ℝ, 0 ≤ ⟪M z, z⟫_ℝ - 2 * t * ‖M z‖ ^ 2 + t ^ 2 * b := fun t ↦ by
        have h2 := hM_quad_nn (z - t • M z)
        rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hM_sym (M z) z,
          real_inner_self_eq_norm_sq] at h2
        linarith
      have hcs : ‖M z‖ ^ 4 ≤ ⟪M z, z⟫_ℝ * b := by
        by_cases hb0 : b = 0
        · have h1 := hquad_t ((⟪M z, z⟫_ℝ + 1) / (2 * ‖M z‖ ^ 2))
          rw [hb0, mul_zero, add_zero] at h1
          have h2 : 2 * ((⟪M z, z⟫_ℝ + 1) / (2 * ‖M z‖ ^ 2)) * ‖M z‖ ^ 2 = ⟪M z, z⟫_ℝ + 1 := by
            field_simp [hMz_sq_pos.ne']
          linarith
        · have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
          have h1 := mul_le_mul_of_nonneg_left (hquad_t (‖M z‖ ^ 2 / b)) hb_pos.le
          have h2 : b * (⟪M z, z⟫_ℝ - 2 * (‖M z‖ ^ 2 / b) * ‖M z‖ ^ 2 +
              (‖M z‖ ^ 2 / b) ^ 2 * b) = b * ⟪M z, z⟫_ℝ - ‖M z‖ ^ 4 := by
            field_simp [hb_pos.ne']
            ring
          linarith
      have hpow4 : ‖M z‖ ^ 4 ≤ ((1 + η * γ) ^ 2 * ‖z‖ ^ 2) * ‖M z‖ ^ 2 := by
        calc ‖M z‖ ^ 4 ≤ ⟪M z, z⟫_ℝ * b := hcs
          _ ≤ ((1 + η * γ) * ‖z‖ ^ 2) * ((1 + η * γ) * ‖M z‖ ^ 2) :=
              mul_le_mul (hM_quad_hi z) (hM_quad_hi (M z)) hb_nn (by positivity)
          _ = ((1 + η * γ) ^ 2 * ‖z‖ ^ 2) * ‖M z‖ ^ 2 := by ring
      have h4 : ‖M z‖ ^ 2 * ‖M z‖ ^ 2 ≤ ((1 + η * γ) ^ 2 * ‖z‖ ^ 2) * ‖M z‖ ^ 2 := by
        linarith [show ‖M z‖ ^ 4 = ‖M z‖ ^ 2 * ‖M z‖ ^ 2 by ring]
      have hsq : ‖M z‖ ^ 2 ≤ ((1 + η * γ) * ‖z‖) ^ 2 := by
        simpa [mul_pow] using le_of_mul_le_mul_right h4 hMz_sq_pos
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hrem_bd : ∀ t ≤ T, ‖g (u t) - g (w t) - H (u t - w t)‖ ≤ (ρ * S) * ‖u t - w t‖ := by
    intro t ht
    let ψ : E → E := fun z ↦ g z - H z
    have hψ_bd : ∀ z ∈ Metric.closedBall xTilde S, ‖B z - H‖ ≤ ρ * S := fun z hz ↦
      (hB_lip z).trans (mul_le_mul_of_nonneg_left
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz) hρ)
    have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ ((hB_deriv z).sub H.hasFDerivAt).hasFDerivWithinAt)
      hψ_bd (convex_closedBall xTilde S)
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hno t ht).2))
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hno t ht).1))
    have h_eq : ψ (u t) - ψ (w t) = g (u t) - g (w t) - H (u t - w t) := by
      dsimp only [ψ]; rw [map_sub]; abel
    exact (congrArg norm h_eq).symm.le.trans (by simpa [norm_sub_rev] using hmv)
  let v : ℕ → E := fun t ↦ u t - w t
  let α : ℕ → ℝ := fun t ↦ ⟪v t, e₁⟫_ℝ
  let q : ℕ → E := fun t ↦ v t - α t • e₁
  let C : ℕ → ℝ := fun t ↦ 2 * (t : ℝ) * η * ρ * S
  have hinv : ∀ t ≤ T,
      (1 - C t) * (1 + η * γ) ^ t * δ ≤ α t ∧
      α t ≤ (1 + C t) * (1 + η * γ) ^ t * δ ∧
      ‖q t‖ ≤ C t * (1 + η * γ) ^ t * δ := by
    intro t
    induction t with
    | zero =>
      intro _
      simp [C, α, q, v, hinit, real_inner_smul_left, he₁_norm]
    | succ k ih =>
      intro hk_succ
      have hk : k ≤ T := Nat.le_of_succ_le hk_succ
      have hk_lt : k < T := hk_succ
      obtain ⟨hα_lo, hα_hi, hq_le⟩ := ih hk
      have hCk : C k ≤ 1 / 2 := by
        dsimp only [C]
        have hkT : (k : ℝ) ≤ T := Nat.cast_le.mpr hk
        nlinarith [mul_nonneg hη.le (mul_nonneg hρ hS.le)]
      have hpow_nn : 0 ≤ (1 + η * γ) ^ k * δ := mul_nonneg (pow_nonneg (by positivity) k) hδ.le
      have hv_norm : ‖v k‖ ≤ 2 * (1 + η * γ) ^ k * δ := by
        have htri : ‖v k‖ ≤ |α k| + ‖q k‖ := by
          have : v k = α k • e₁ + q k := by dsimp only [q]; abel
          calc ‖v k‖ ≤ ‖α k • e₁‖ + ‖q k‖ := by rw [this]; exact norm_add_le _ _
            _ = |α k| + ‖q k‖ := by rw [norm_smul, Real.norm_eq_abs, he₁_norm, mul_one]
        have hα_abs : |α k| ≤ (1 + C k) * (1 + η * γ) ^ k * δ := by
          rw [abs_le]
          constructor
          · have h1 : -(1 + C k) ≤ 1 - C k := by linarith [show 0 ≤ C k by dsimp [C]; positivity]
            nlinarith
          · exact hα_hi
        nlinarith
      let Δk : E := g (u k) - g (w k) - H (v k)
      have hΔ_bd : ‖Δk‖ ≤ 2 * (ρ * S) * (1 + η * γ) ^ k * δ := by
        calc ‖Δk‖ ≤ (ρ * S) * ‖v k‖ := hrem_bd k hk
          _ ≤ (ρ * S) * (2 * (1 + η * γ) ^ k * δ) :=
              mul_le_mul_of_nonneg_left hv_norm (mul_nonneg hρ hS.le)
          _ = 2 * (ρ * S) * (1 + η * γ) ^ k * δ := by ring
      have hv_succ : v (k + 1) = M (v k) - η • Δk := by
        dsimp only [v, M, Δk]
        rw [hstep_u k hk_lt, hstep_w k hk_lt, sub_apply, ContinuousLinearMap.id_apply, smul_apply]
        simp only [smul_sub]
        abel
      have hMe₁ : M e₁ = (1 + η * γ) • e₁ := by
        dsimp only [M]
        rw [sub_apply, ContinuousLinearMap.id_apply, smul_apply, hB_eig, smul_smul,
          mul_neg, neg_smul, sub_neg_eq_add, add_smul, one_smul]
      have hMe₁_inner : ⟪M (q k), e₁⟫_ℝ = 0 := by
        have hq_orth : ⟪q k, e₁⟫_ℝ = 0 := by
          dsimp only [q]
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm,
            one_pow, mul_one, sub_self]
        have hsymM (a₁ a₂ : E) : ⟪M a₁, a₂⟫_ℝ = ⟪a₁, M a₂⟫_ℝ := by
          have hsymH : ⟪H a₁, a₂⟫_ℝ = ⟪a₁, H a₂⟫_ℝ := hB_sym a₁ a₂
          dsimp only [M]
          rw [sub_apply, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
            smul_apply, smul_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
            real_inner_smul_right, hsymH]
        rw [hsymM (q k) e₁, hMe₁, real_inner_smul_right, hq_orth, mul_zero]
      have hα_succ : α (k + 1) = (1 + η * γ) * α k - η * ⟪Δk, e₁⟫_ℝ := by
        have hv_split : v k = α k • e₁ + q k := by dsimp only [q]; abel
        have hMq : ⟪M (v k), e₁⟫_ℝ = (1 + η * γ) * α k := by
          calc ⟪M (v k), e₁⟫_ℝ
              = ⟪M (α k • e₁ + q k), e₁⟫_ℝ := by rw [← hv_split]
            _ = ⟪α k • M e₁ + M (q k), e₁⟫_ℝ := by rw [map_add, map_smul]
            _ = α k * ⟪(1 + η * γ) • e₁, e₁⟫_ℝ + ⟪M (q k), e₁⟫_ℝ := by
                rw [inner_add_left, real_inner_smul_left, hMe₁]
            _ = (1 + η * γ) * α k := by
                rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm, one_pow, mul_one,
                  hMe₁_inner, add_zero, mul_comm]
        dsimp only [α]
        rw [hv_succ, inner_sub_left, real_inner_smul_left, hMq]
      have hq_succ : q (k + 1) = M (q k) - η • (Δk - ⟪Δk, e₁⟫_ℝ • e₁) := by
        have hv_split : v k = α k • e₁ + q k := by dsimp only [q]; abel
        have hMv : M (v k) = (α k * (1 + η * γ)) • e₁ + M (q k) := by
          calc M (v k) = M (α k • e₁ + q k) := by rw [← hv_split]
            _ = α k • M e₁ + M (q k) := by rw [map_add, map_smul]
            _ = (α k * (1 + η * γ)) • e₁ + M (q k) := by rw [hMe₁, smul_smul]
        dsimp only [q]
        rw [hv_succ, hα_succ, hMv]
        simp only [sub_smul, smul_sub, smul_smul]
        rw [mul_comm (1 + η * γ) (α k)]
        abel
      have hΔ_inner : |⟪Δk, e₁⟫_ℝ| ≤ ‖Δk‖ := by
        calc |⟪Δk, e₁⟫_ℝ| ≤ ‖Δk‖ * ‖e₁‖ := abs_real_inner_le_norm _ _
          _ = ‖Δk‖ := by rw [he₁_norm, mul_one]
      have hΔ_proj : ‖Δk - ⟪Δk, e₁⟫_ℝ • e₁‖ ≤ ‖Δk‖ := by
        set cΔ : ℝ := ⟪Δk, e₁⟫_ℝ
        have horth : ⟪Δk - cΔ • e₁, cΔ • e₁⟫_ℝ = 0 := by
          rw [real_inner_smul_right, inner_sub_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, he₁_norm, one_pow, mul_one, sub_self, mul_zero]
        have hpyth : ‖(Δk - cΔ • e₁) + cΔ • e₁‖ ^ 2 =
            ‖Δk - cΔ • e₁‖ ^ 2 + ‖cΔ • e₁‖ ^ 2 := by
          simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth
        rw [sub_add_cancel] at hpyth
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
        linarith [sq_nonneg ‖cΔ • e₁‖]
      have hC_succ : C (k + 1) = C k + 2 * η * ρ * S := by
        dsimp only [C]
        push_cast
        ring
      have h1ηγ : 1 ≤ 1 + η * γ := by linarith [mul_pos hη hγ]
      have hηΔ : η * ‖Δk‖ ≤ (2 * η * ρ * S) * (1 + η * γ) ^ (k + 1) * δ := by
        calc η * ‖Δk‖ ≤ η * (2 * (ρ * S) * (1 + η * γ) ^ k * δ) :=
              mul_le_mul_of_nonneg_left hΔ_bd hη.le
          _ = (2 * η * ρ * S) * ((1 + η * γ) ^ k * δ) := by ring
          _ ≤ (2 * η * ρ * S) * ((1 + η * γ) ^ (k + 1) * δ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc (1 + η * γ) ^ k * δ = 1 * ((1 + η * γ) ^ k * δ) := (one_mul _).symm
                _ ≤ (1 + η * γ) * ((1 + η * γ) ^ k * δ) :=
                    mul_le_mul_of_nonneg_right h1ηγ hpow_nn
                _ = (1 + η * γ) ^ (k + 1) * δ := by ring
          _ = (2 * η * ρ * S) * (1 + η * γ) ^ (k + 1) * δ := by ring
      have h_abs := abs_le.mp hΔ_inner
      refine ⟨?_, ?_, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left hα_lo (by positivity : 0 ≤ 1 + η * γ)
        have h2 := mul_le_mul_of_nonneg_left h_abs.2 hη.le
        rw [hα_succ, hC_succ]
        nlinarith [show (1 - C k) * (1 + η * γ) ^ (k + 1) * δ =
          (1 + η * γ) * ((1 - C k) * (1 + η * γ) ^ k * δ) by ring]
      · have h1 := mul_le_mul_of_nonneg_left hα_hi (by positivity : 0 ≤ 1 + η * γ)
        have h2 := mul_le_mul_of_nonneg_left h_abs.1 hη.le
        rw [hα_succ, hC_succ]
        nlinarith [show (1 + C k) * (1 + η * γ) ^ (k + 1) * δ =
          (1 + η * γ) * ((1 + C k) * (1 + η * γ) ^ k * δ) by ring]
      · calc ‖q (k + 1)‖
            ≤ ‖M (q k)‖ + ‖η • (Δk - ⟪Δk, e₁⟫_ℝ • e₁)‖ := by
              rw [hq_succ]
              exact norm_sub_le _ _
          _ ≤ (1 + η * γ) * ‖q k‖ + η * ‖Δk - ⟪Δk, e₁⟫_ℝ • e₁‖ := by
              refine add_le_add (hM_op (q k)) ?_
              rw [norm_smul, Real.norm_of_nonneg hη.le]
          _ ≤ (1 + η * γ) * (C k * (1 + η * γ) ^ k * δ) + η * ‖Δk‖ :=
              add_le_add (mul_le_mul_of_nonneg_left hq_le (by positivity))
                (mul_le_mul_of_nonneg_left hΔ_proj hη.le)
          _ ≤ C k * (1 + η * γ) ^ (k + 1) * δ + (2 * η * ρ * S) * (1 + η * γ) ^ (k + 1) * δ := by
              have heq : (1 + η * γ) * (C k * (1 + η * γ) ^ k * δ) =
                  C k * (1 + η * γ) ^ (k + 1) * δ := by ring
              linarith
          _ = C (k + 1) * (1 + η * γ) ^ (k + 1) * δ := by rw [hC_succ]; ring
  have hCT : C T ≤ 1 / 2 := by dsimp only [C]; linarith
  have hαT : (1 / 2 : ℝ) * (1 + η * γ) ^ T * δ ≤ α T := by
    have h1 := (hinv T le_rfl).1
    have hpow_nn : 0 ≤ (1 + η * γ) ^ T * δ := mul_nonneg (pow_nonneg (by positivity) T) hδ.le
    nlinarith
  have hvT_le : α T ≤ 2 * S := by
    have h1 : α T ≤ ‖v T‖ := by
      calc α T ≤ |α T| := le_abs_self _
        _ ≤ ‖v T‖ * ‖e₁‖ := abs_real_inner_le_norm _ _
        _ = ‖v T‖ := by rw [he₁_norm, mul_one]
    have h2 : ‖v T‖ ≤ 2 * S := by
      calc ‖v T‖ = ‖(u T - xTilde) - (w T - xTilde)‖ := by dsimp only [v]; congr 1; abel
        _ ≤ ‖u T - xTilde‖ + ‖w T - xTilde‖ := norm_sub_le _ _
        _ ≤ S + S := add_le_add (hno T le_rfl).1 (hno T le_rfl).2
        _ = 2 * S := by ring
    exact h1.trans h2
  linarith

/-- **Perturbed ball stuck-region measure bound** `[jin2017]`:
if a measurable subset `K ⊆ Metric.closedBall xTilde r` has width at most `δ₀` along a unit
direction `e₁` (`∀ x ∈ K, ∀ y ∈ K, ∀ s, x - y = s • e₁ → |s| ≤ δ₀`), then for any Haar measure
`μ`, `μ K ≤ ENNReal.ofReal (√(finrank ℝ E + 1) * δ₀ / r) * μ (Metric.closedBall xTilde r)`. -/
@[main_result, cite jin2017 "Lemma 14, perturbation ball stuck-region probability bound",
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := lastIterate) (rate := "O(sqrt(d) * delta_0 / r) stuck-region volume")]
theorem pgd_ball_stuck_measure_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {xTilde e₁ : E} {r δ₀ : ℝ} {K : Set E}
    (hr : 0 < r) (hδ₀ : 0 ≤ δ₀) (he₁ : ‖e₁‖ = 1)
    (hK_sub : K ⊆ Metric.closedBall xTilde r)
    (hK_meas : MeasurableSet K)
    (hwidth : ∀ x ∈ K, ∀ y ∈ K, ∀ s : ℝ, x - y = s • e₁ → |s| ≤ δ₀) :
    μ K ≤ ENNReal.ofReal (√((Module.finrank ℝ E : ℝ) + 1) * δ₀ / r) *
      μ (Metric.closedBall xTilde r) := by
  let V : Submodule ℝ E := (Submodule.span ℝ {e₁})ᗮ
  have he₁_orth (v : V) : ⟪e₁, (v : E)⟫_ℝ = 0 := by
    have hv := v.2
    rw [Submodule.mem_orthogonal] at hv
    exact hv e₁ (Submodule.subset_span (Set.mem_singleton e₁))
  let L : (ℝ × V) ≃L[ℝ] E :=
    { toFun := fun p ↦ p.1 • e₁ + (p.2 : E)
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
        abel
      map_smul' := fun c p ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul]; rfl
      invFun := fun z ↦
        (⟪e₁, z⟫_ℝ, ⟨z - ⟪e₁, z⟫_ℝ • e₁, by
          rw [Submodule.mem_orthogonal]
          intro u hu
          rw [Submodule.mem_span_singleton] at hu
          obtain ⟨c, rfl⟩ := hu
          rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq, he₁, one_pow, mul_one, sub_self, mul_zero]⟩)
      left_inv := fun ⟨t, v⟩ ↦ by
        apply Prod.ext
        · simp [inner_add_right, real_inner_smul_right, he₁, he₁_orth v]
        · apply Subtype.ext
          have ht : ⟪e₁, t • e₁ + (v : E)⟫_ℝ = t := by
            simp [inner_add_right, real_inner_smul_right, he₁, he₁_orth v]
          change (t • e₁ + (v : E)) - ⟪e₁, t • e₁ + (v : E)⟫_ℝ • e₁ = (v : E)
          rw [ht]
          abel
      right_inv := fun z ↦ by simp
      continuous_toFun := (continuous_fst.smul continuous_const).add
        (continuous_subtype_val.comp continuous_snd)
      continuous_invFun := by
        refine Continuous.prodMk ((innerSL ℝ e₁).continuous) ?_
        exact Continuous.subtype_mk
          (continuous_id.sub (((innerSL ℝ e₁).continuous).smul continuous_const)) (by
            intro z
            rw [Submodule.mem_orthogonal]
            intro u hu
            rw [Submodule.mem_span_singleton] at hu
            obtain ⟨c, rfl⟩ := hu
            rw [real_inner_smul_left]
            change c * ⟪e₁, z - ⟪e₁, z⟫_ℝ • e₁⟫_ℝ = 0
            rw [inner_sub_right, real_inner_smul_right,
              real_inner_self_eq_norm_sq, he₁, one_pow, mul_one, sub_self, mul_zero]) }
  have hL_norm_sq (t : ℝ) (v : V) : ‖L (t, v)‖ ^ 2 = t ^ 2 + ‖v‖ ^ 2 := by
    have horth : ⟪t • e₁, (v : E)⟫_ℝ = 0 := by
      rw [real_inner_smul_left, he₁_orth v, mul_zero]
    have hpyth : ‖t • e₁ + (v : E)‖ ^ 2 = ‖t • e₁‖ ^ 2 + ‖(v : E)‖ ^ 2 := by
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    change ‖t • e₁ + (v : E)‖ ^ 2 = t ^ 2 + ‖(v : E)‖ ^ 2
    rw [hpyth, norm_smul, Real.norm_eq_abs, he₁, mul_one, sq_abs]
  let K₀ : Set E := (fun z ↦ z - xTilde) '' K
  have hK_eq_trans : μ K = μ K₀ := by
    have hpre : (fun z ↦ z + (-xTilde)) ⁻¹' K₀ = K := by
      ext z
      constructor
      · rintro ⟨y, hyK, hy_eq⟩
        dsimp only at hy_eq
        have hz : z = y := by
          have : z + (-xTilde) = y + (-xTilde) := by
            simpa [sub_eq_add_neg] using hy_eq.symm
          exact add_right_cancel this
        exact hz ▸ hyK
      · intro hzK
        exact ⟨z, hzK, by abel⟩
    calc μ K = μ ((fun z ↦ z + (-xTilde)) ⁻¹' K₀) := by rw [hpre]
      _ = μ K₀ := by rw [measure_preimage_add_right]
  have hball_eq_trans : μ (Metric.closedBall xTilde r) = μ (Metric.closedBall (0 : E) r) := by
    have hpre : Metric.closedBall (0 : E) r =
        (fun z ↦ z + xTilde) ⁻¹' Metric.closedBall xTilde r := by
      ext z
      simp only [Metric.mem_closedBall, Set.mem_preimage, dist_eq_norm,
        sub_zero, add_sub_cancel_right]
    rw [hpre, measure_preimage_add_right]
  rw [hK_eq_trans, hball_eq_trans]
  let A : Set (ℝ × V) := L ⁻¹' K₀
  let B : Set (ℝ × V) := L ⁻¹' Metric.closedBall (0 : E) r
  have hK₀_sub : K₀ ⊆ Metric.closedBall (0 : E) r := by
    rintro _ ⟨x, hxK, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx := Metric.mem_closedBall.mp (hK_sub hxK)
    rwa [dist_eq_norm] at hx
  have hK₀_meas : MeasurableSet K₀ := by
    have hpre : K₀ = (fun z ↦ z + xTilde) ⁻¹' K := by
      ext z
      constructor
      · rintro ⟨y, hyK, rfl⟩
        change (y - xTilde) + xTilde ∈ K
        rwa [sub_add_cancel]
      · intro hz
        exact ⟨z + xTilde, hz, by abel⟩
    rw [hpre]
    exact hK_meas.preimage (measurable_id.add_const xTilde)
  let _instM : MeasurableSpace V := borel V
  have _instB : BorelSpace V := ⟨rfl⟩
  let ν : Measure V := Measure.addHaar
  let pmeas : Measure (ℝ × V) := (volume : Measure ℝ).prod ν
  let ηmeas : Measure (ℝ × V) := Measure.map L.symm μ
  have hη_haar : ηmeas.IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map μ L.symm.toAddMonoidHom L.symm.continuous
      L.symm.surjective (homeomorph_tendsto_cocompact L.symm.toHomeomorph)
  have hA_meas : MeasurableSet A := hK₀_meas.preimage L.continuous.measurable
  have hA_pmeas : pmeas A ≤ ENNReal.ofReal δ₀ * ν (Metric.closedBall (0 : V) r) := by
    dsimp only [pmeas]
    rw [Measure.prod_apply_symm hA_meas]
    have hfib_le (v : V) :
        volume ((fun t : ℝ ↦ (t, v)) ⁻¹' A) ≤
          Set.indicator (Metric.closedBall (0 : V) r)
            (fun _ ↦ ENNReal.ofReal δ₀) v := by
      by_cases hv : v ∈ Metric.closedBall (0 : V) r
      · rw [Set.indicator_of_mem hv]
        let fib := (fun t : ℝ ↦ (t, v)) ⁻¹' A
        by_cases hne : fib.Nonempty
        · have hne' : fib.Nonempty := hne
          have hbdd_fib : BddBelow fib := by
            refine ⟨-r, fun t ht ↦ ?_⟩
            have hL_ball := hK₀_sub ht
            rw [Metric.mem_closedBall, dist_zero_right] at hL_ball
            have hsq : t ^ 2 ≤ r ^ 2 := by
              have := hL_norm_sq t v
              nlinarith [sq_nonneg ‖v‖, sq_le_sq₀ (norm_nonneg _) hr.le |>.mpr hL_ball]
            exact (abs_le.mp ((sq_le_sq₀ (abs_nonneg t) hr.le).mp (by simpa [sq_abs] using hsq))).1
          let a := sInf fib
          have hsub_tight : fib ⊆ Set.Icc a (a + δ₀) := by
            intro t ht
            refine ⟨csInf_le hbdd_fib ht, ?_⟩
            have hdiff_le : t - δ₀ ≤ a := by
              refine le_csInf hne' fun t' ht' ↦ ?_
              obtain ⟨y', hy'K, hy'_eq⟩ := ht'
              obtain ⟨y, hyK, hy_eq⟩ := ht
              dsimp only at hy_eq hy'_eq
              have hdiff : y - y' = (t - t') • e₁ := by
                have h1 : y - y' = (y - xTilde) - (y' - xTilde) := by abel
                rw [h1, hy_eq, hy'_eq]
                change L (t, v) - L (t', v) = (t - t') • e₁
                simp [L, sub_smul]
              have habs := hwidth y hyK y' hy'K (t - t') hdiff
              linarith [(abs_le.mp habs).2]
            linarith
          calc volume ((fun t : ℝ ↦ (t, v)) ⁻¹' A) ≤ volume (Set.Icc a (a + δ₀)) :=
                measure_mono hsub_tight
            _ = ENNReal.ofReal ((a + δ₀) - a) := Real.volume_Icc
            _ = ENNReal.ofReal δ₀ := by ring_nf
        · change volume fib ≤ ENNReal.ofReal δ₀
          rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
          exact bot_le
      · rw [Set.indicator_of_notMem hv]
        have hemp : (fun t : ℝ ↦ (t, v)) ⁻¹' A = ∅ := by
          ext t
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro ht
          have hL_ball := hK₀_sub ht
          rw [Metric.mem_closedBall, dist_zero_right] at hL_ball
          have hv_sq : ‖v‖ ^ 2 ≤ r ^ 2 := by
            have := hL_norm_sq t v
            nlinarith [sq_nonneg t, sq_le_sq₀ (norm_nonneg _) hr.le |>.mpr hL_ball]
          have hv_le : ‖v‖ ≤ r :=
            (sq_le_sq₀ (norm_nonneg _) hr.le).mp hv_sq
          exact hv (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))
        rw [hemp, measure_empty]
    calc ∫⁻ v : V, volume ((fun t : ℝ ↦ (t, v)) ⁻¹' A) ∂ν
        ≤ ∫⁻ v : V, Set.indicator (Metric.closedBall (0 : V) r)
            (fun _ ↦ ENNReal.ofReal δ₀) v ∂ν := lintegral_mono hfib_le
      _ = ENNReal.ofReal δ₀ * ν (Metric.closedBall (0 : V) r) := by
          rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
  let d : ℕ := Module.finrank ℝ E
  let t₀ : ℝ := r / √((d : ℝ) + 1)
  let c : ℝ := √(1 - 1 / ((d : ℝ) + 1))
  have hc_pos : 0 < c := by
    refine Real.sqrt_pos.mpr ?_
    have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by norm_num
    have hdiv : 1 / ((d : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hd1 (by positivity)
    have hlt : 1 / ((d : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hd_pos : 0 < d := by
        by_contra h0
        have : d = 0 := Nat.le_zero.mp (not_lt.mp h0)
        have hsub : Subsingleton E := Module.finrank_zero_iff.mp this
        have : e₁ = 0 := Subsingleton.elim _ _
        rw [this, norm_zero] at he₁
        linarith
      linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd_pos]
    linarith
  have hrect_sub : Set.Icc (-t₀) t₀ ×ˢ Metric.closedBall (0 : V) (c * r) ⊆ B := by
    intro ⟨t, v⟩ ⟨ht, hv⟩
    change L (t, v) ∈ Metric.closedBall (0 : E) r
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [← sq_le_sq₀ (norm_nonneg _) hr.le, hL_norm_sq t v]
    have ht_sq : t ^ 2 ≤ r ^ 2 / ((d : ℝ) + 1) := by
      have habs : |t| ≤ t₀ := abs_le.mpr ht
      have hsq : t ^ 2 ≤ t₀ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have ht₀_sq : t₀ ^ 2 = r ^ 2 / ((d : ℝ) + 1) := by
        dsimp only [t₀]
        rw [div_pow, Real.sq_sqrt (by positivity)]
      exact hsq.trans_eq ht₀_sq
    have hv_sq : ‖v‖ ^ 2 ≤ (1 - 1 / ((d : ℝ) + 1)) * r ^ 2 := by
      have hbv := Metric.mem_closedBall.mp hv
      rw [dist_zero_right] at hbv
      have hsq : ‖v‖ ^ 2 ≤ (c * r) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbv 2
      have hcr_sq : (c * r) ^ 2 = (1 - 1 / ((d : ℝ) + 1)) * r ^ 2 := by
        rw [mul_pow]
        dsimp only [c]
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have hdiv : 1 / ((d : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        rw [Real.sq_sqrt (by linarith)]
      exact hsq.trans_eq hcr_sq
    nlinarith [show r ^ 2 / ((d : ℝ) + 1) + (1 - 1 / ((d : ℝ) + 1)) * r ^ 2 = r ^ 2 by ring]
  have hd_pos : 0 < d := by
    by_contra h0
    have : d = 0 := Nat.le_zero.mp (not_lt.mp h0)
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp this
    have : e₁ = 0 := Subsingleton.elim _ _
    rw [this, norm_zero] at he₁
    linarith
  have hfin_V : Module.finrank ℝ V + 1 = d := by
    have hspan_dim : Module.finrank ℝ (Submodule.span ℝ ({e₁} : Set E)) = 1 :=
      finrank_span_singleton (by intro h; rw [h, norm_zero] at he₁; linarith)
    have htot := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({e₁} : Set E))
    rw [hspan_dim, add_comm] at htot
    exact htot
  have hc_pow : (1 / 2 : ℝ) ≤ c ^ Module.finrank ℝ V := by
    have hc2 : c ^ 2 = (d : ℝ) / ((d : ℝ) + 1) := by
      dsimp only [c]
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hdiv : 1 / ((d : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      rw [Real.sq_sqrt (by linarith)]
      field_simp
      ring
    have hinv_le : ((d : ℝ) + 1) / (d : ℝ) ≤ Real.exp (1 / (d : ℝ)) := by
      have h1 : 1 / (d : ℝ) + 1 ≤ Real.exp (1 / (d : ℝ)) := Real.add_one_le_exp _
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have heq : ((d : ℝ) + 1) / (d : ℝ) = 1 / (d : ℝ) + 1 := by
        field_simp
        ring
      rwa [heq]
    have hpow_inv : (((d : ℝ) + 1) / (d : ℝ)) ^ Module.finrank ℝ V ≤ 4 := by
      have hV_le : (Module.finrank ℝ V : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (by omega : Module.finrank ℝ V ≤ d)
      calc (((d : ℝ) + 1) / (d : ℝ)) ^ Module.finrank ℝ V
          ≤ (Real.exp (1 / (d : ℝ))) ^ Module.finrank ℝ V :=
            pow_le_pow_left₀ (by positivity) hinv_le _
        _ = Real.exp ((Module.finrank ℝ V : ℝ) * (1 / (d : ℝ))) := by
            rw [← Real.exp_nat_mul]
        _ ≤ Real.exp 1 := by
            refine Real.exp_le_exp.mpr ?_
            have hd_pos_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
            rw [mul_one_div, div_le_one hd_pos_r]
            exact hV_le
        _ ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have hsq_pow :
        (c ^ Module.finrank ℝ V) ^ 2 * (((d : ℝ) + 1) / (d : ℝ)) ^ Module.finrank ℝ V = 1 := by
      rw [← pow_mul, mul_comm (Module.finrank ℝ V) 2, pow_mul, hc2, ← mul_pow]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hcancel : ((d : ℝ) / ((d : ℝ) + 1)) * (((d : ℝ) + 1) / (d : ℝ)) = 1 := by
        field_simp
      rw [hcancel, one_pow]
    have hsq_ge : (1 / 4 : ℝ) ≤ (c ^ Module.finrank ℝ V) ^ 2 := by
      have hpos1 : 0 < (c ^ Module.finrank ℝ V) ^ 2 := pow_pos (pow_pos hc_pos _) 2
      nlinarith
    rw [← sq_le_sq₀ (by positivity) (pow_nonneg hc_pos.le _)]
    linarith
  have hB_pmeas :
      ENNReal.ofReal (r / √((d : ℝ) + 1)) * ν (Metric.closedBall (0 : V) r) ≤ pmeas B := by
    have hsmul_set : Metric.closedBall (0 : V) (c * r) = c • Metric.closedBall (0 : V) r := by
      ext v
      simp only [Metric.mem_closedBall, dist_zero_right,
        Set.mem_smul_set_iff_inv_smul_mem₀ hc_pos.ne',
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      constructor
      · intro h
        calc c⁻¹ * ‖v‖ ≤ c⁻¹ * (c * r) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc_pos.le)
          _ = r := by field_simp [hc_pos.ne']
      · intro h
        calc ‖v‖ = c * (c⁻¹ * ‖v‖) := by field_simp [hc_pos.ne']
          _ ≤ c * r := mul_le_mul_of_nonneg_left h hc_pos.le
    have hν_ball :
        ENNReal.ofReal (1 / 2 : ℝ) * ν (Metric.closedBall (0 : V) r) ≤
          ν (Metric.closedBall (0 : V) (c * r)) := by
      rw [hsmul_set, Measure.addHaar_smul ν c (Metric.closedBall (0 : V) r),
        abs_of_nonneg (pow_nonneg hc_pos.le _)]
      gcongr
    have hvol_Icc : volume (Set.Icc (-t₀) t₀) = ENNReal.ofReal (2 * t₀) := by
      rw [Real.volume_Icc]
      ring_nf
    calc ENNReal.ofReal (r / √((d : ℝ) + 1)) * ν (Metric.closedBall (0 : V) r)
        = (ENNReal.ofReal (2 * t₀) * ENNReal.ofReal (1 / 2 : ℝ)) *
            ν (Metric.closedBall (0 : V) r) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 2
            dsimp only [t₀]
            ring
      _ = ENNReal.ofReal (2 * t₀) *
            (ENNReal.ofReal (1 / 2 : ℝ) * ν (Metric.closedBall (0 : V) r)) := mul_assoc _ _ _
      _ ≤ volume (Set.Icc (-t₀) t₀) * ν (Metric.closedBall (0 : V) (c * r)) := by
          rw [hvol_Icc]
          gcongr
      _ = pmeas (Set.Icc (-t₀) t₀ ×ˢ Metric.closedBall (0 : V) (c * r)) := by
          dsimp only [pmeas]
          rw [Measure.prod_prod]
      _ ≤ pmeas B := measure_mono hrect_sub
  have hprod_le :
      pmeas A ≤ ENNReal.ofReal (√((d : ℝ) + 1) * δ₀ / r) * pmeas B := by
    have hcoeff : ENNReal.ofReal δ₀ =
        ENNReal.ofReal (√((d : ℝ) + 1) * δ₀ / r) * ENNReal.ofReal (r / √((d : ℝ) + 1)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hsqrt_ne : √((d : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hr.ne', hsqrt_ne]
    calc pmeas A ≤ ENNReal.ofReal δ₀ * ν (Metric.closedBall (0 : V) r) := hA_pmeas
      _ = ENNReal.ofReal (√((d : ℝ) + 1) * δ₀ / r) *
            (ENNReal.ofReal (r / √((d : ℝ) + 1)) * ν (Metric.closedBall (0 : V) r)) := by
          rw [hcoeff, mul_assoc]
      _ ≤ ENNReal.ofReal (√((d : ℝ) + 1) * δ₀ / r) * pmeas B := by
          gcongr
  have hη_le := addHaar_le_mul_of_prod_le ν ηmeas hprod_le
  have hA_eq : ηmeas A = μ K₀ := by
    dsimp only [ηmeas, A]
    rw [Measure.map_apply L.symm.continuous.measurable (hK₀_meas.preimage L.continuous.measurable)]
    congr 1
    ext z
    simp
  have hB_eq : ηmeas B = μ (Metric.closedBall (0 : E) r) := by
    dsimp only [ηmeas, B]
    rw [Measure.map_apply L.symm.continuous.measurable
      (measurableSet_closedBall.preimage L.continuous.measurable)]
    congr 1
    ext z
    simp
  rwa [hA_eq, hB_eq] at hη_le

/-- **Perturbed gradient descent second-order complexity** `[jin2017]`:
consider an `ℓ`-gradient-Lipschitz objective `f : E → ℝ` bounded below by `fStar` with checkpoints
`k : ℕ → ℕ` (`k 0 = 0`) partitioned into:
- large-gradient steps (`‖g (x (k m))‖ ≥ ε`, `k (m + 1) = k m + 1`, step `x (k m) - η • g`),
- negative-curvature escape epochs (`‖g (x (k m))‖ < ε`, `⟪B (x (k m)) z, z⟫ < -√(ρ ε) ‖z‖²`,
  taking at most `T_esc` steps and decreasing `f` by at least `Δ_esc > 0`).
Within `M` epochs (whenever `(f (x 0) - fStar) < M * min ((η / 2) * ε ^ 2) Δ_esc`), the trajectory
visits an `(ε, √(ρ ε))`-second-order stationary point at some step `t ≤ M * max 1 T_esc`. -/
@[main_result, cite jin2017 "Theorem 3, polynomial complexity to second-order stationarity",
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := bestIterate) (rate := "O((f(x_0) - f*) / min(eta eps^2, Delta_esc)) epochs")]
theorem pgd_second_order_complexity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} {B : E → E →L[ℝ] E} {x : ℕ → E} {k : ℕ → ℕ}
    {L η ε ρ fStar Δ_esc : ℝ} {T_esc M : ℕ}
    (hL : 0 < L) (hη : 0 < η) (hη_le : η * L ≤ 1) (hε : 0 < ε) (hΔ : 0 < Δ_esc)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hLip : LipschitzWith (Real.toNNReal L) g)
    (hlb : ∀ z, fStar ≤ f z)
    (hk0 : k 0 = 0)
    (hgrad_step : ∀ m < M, ε < ‖g (x (k m))‖ →
      k (m + 1) = k m + 1 ∧ x (k (m + 1)) = x (k m) - η • g (x (k m)))
    (hesc_step : ∀ m < M, ‖g (x (k m))‖ ≤ ε →
      (∃ z : E, ⟪B (x (k m)) z, z⟫_ℝ < -√(ρ * ε) * ‖z‖ ^ 2) →
      k (m + 1) ≤ k m + T_esc ∧ f (x (k (m + 1))) ≤ f (x (k m)) - Δ_esc)
    (hM : f (x 0) - fStar < (M : ℝ) * min ((η / 2) * ε ^ 2) Δ_esc) :
    ∃ m < M, k m ≤ M * max 1 T_esc ∧
      ‖g (x (k m))‖ ≤ ε ∧ ∀ z : E, -√(ρ * ε) * ‖z‖ ^ 2 ≤ ⟪B (x (k m)) z, z⟫_ℝ := by
  let δ := min ((η / 2) * ε ^ 2) Δ_esc
  have hδ_pos : 0 < δ := lt_min (by positivity) hΔ
  by_contra hno
  push Not at hno
  have hphase : ∀ m < M,
      k (m + 1) ≤ k m + max 1 T_esc ∧ f (x (k (m + 1))) ≤ f (x (k m)) - δ := by
    intro m hm
    by_cases hg : ε < ‖g (x (k m))‖
    · obtain ⟨hk_eq, hx_eq⟩ := hgrad_step m hm hg
      have hdec := pgd_large_gradient_descent hL hη hη_le hf hLip (x (k m))
      rw [← hx_eq] at hdec
      have hge : δ ≤ (η / 2) * ‖g (x (k m))‖ ^ 2 := by
        calc δ ≤ (η / 2) * ε ^ 2 := min_le_left _ _
          _ ≤ (η / 2) * ‖g (x (k m))‖ ^ 2 := by gcongr
      refine ⟨?_, by linarith⟩
      rw [hk_eq]
      exact Nat.add_le_add_left (le_max_left 1 T_esc) _
    · have hg_le : ‖g (x (k m))‖ ≤ ε := not_lt.mp hg
      have hcurv : ∃ z : E, ⟪B (x (k m)) z, z⟫_ℝ < -√(ρ * ε) * ‖z‖ ^ 2 := by
        by_contra hno_z
        push Not at hno_z
        have hk_le : k m ≤ M * max 1 T_esc := by
          have hall : ∀ j ≤ M, k j ≤ j * max 1 T_esc := by
            intro j
            induction j with
            | zero => intro _; simp [hk0]
            | succ r ihr =>
              intro hr
              have hrM : r < M := hr
              by_cases hgr : ε < ‖g (x (k r))‖
              · rw [(hgrad_step r hrM hgr).1]
                have := ihr (Nat.le_of_succ_le hr)
                have h1 : 1 ≤ max 1 T_esc := le_max_left 1 T_esc
                linarith [show (r + 1) * max 1 T_esc = r * max 1 T_esc + max 1 T_esc by ring]
              · have hcr : ∃ z, ⟪B (x (k r)) z, z⟫_ℝ < -√(ρ * ε) * ‖z‖ ^ 2 := by
                  by_contra hc_no
                  push Not at hc_no
                  obtain ⟨z, hz⟩ := hno r hrM (ihr (Nat.le_of_succ_le hr) |>.trans
                    (Nat.mul_le_mul_right _ (Nat.le_of_succ_le hr))) (not_lt.mp hgr)
                  linarith [hc_no z]
                have := (hesc_step r hrM (not_lt.mp hgr) hcr).1
                have := ihr (Nat.le_of_succ_le hr)
                have h2 : T_esc ≤ max 1 T_esc := le_max_right 1 T_esc
                linarith [show (r + 1) * max 1 T_esc = r * max 1 T_esc + max 1 T_esc by ring]
          exact (hall m hm.le).trans (Nat.mul_le_mul_right _ hm.le)
        exact absurd (hno m hm hk_le hg_le) (by push Not; exact hno_z)
      obtain ⟨hk_le, hf_dec⟩ := hesc_step m hm hg_le hcurv
      exact ⟨hk_le.trans (Nat.add_le_add_left (le_max_right 1 T_esc) _),
        hf_dec.trans (sub_le_sub_left (min_le_right _ _) _)⟩
  have hdrop : ∀ m ≤ M, f (x (k m)) ≤ f (x 0) - (m : ℝ) * δ := by
    intro m
    induction m with
    | zero => intro _; simp [hk0]
    | succ r ihr =>
      intro hr
      have h1 := ihr (Nat.le_of_succ_le hr)
      have h2 := (hphase r hr).2
      push_cast
      linarith
  have hM_drop := hdrop M le_rfl
  linarith [hlb (x (k M))]

end PerturbedGradientDescent

end OptimizationDynamics
