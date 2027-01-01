/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Data.EReal.Basic
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# von Neumann, Hopf–Garsia Maximal, and Birkhoff–Khinchin Ergodic Theorems

Three cornerstones of ergodic theory built directly on Mathlib's `birkhoffSum`, `birkhoffAverage`,
`MeasurePreserving`, `Ergodic`, `Lp.compMeasurePreserving`, and Hilbert-space adjoints:

1. **von Neumann Mean Ergodic Theorem (1932, Riesz's contraction proof)**:
   - `ker_id_sub_eq_ker_id_sub_adjoint`: for ANY `[RCLike 𝕜]`, complete Hilbert space `H`, and
     contraction `T : H →L[𝕜] H` (`‖T‖ ≤ 1`),
     `LinearMap.ker (1 - T).toLinearMap = LinearMap.ker (1 - T.adjoint).toLinearMap`.
   - `von_neumann_mean_ergodic`: `∀ x : H`,
     `(n : 𝕜)⁻¹ • ∑ k ∈ Finset.range n, T^[k] x → K.starProjection x` where
     `K := LinearMap.ker (1 - T).toLinearMap`.
   - `von_neumann_l2_ergodic`: Koopman `L²` corollary for ANY `MeasurePreserving f μ μ`
     (arbitrary measurable space `α`, arbitrary measure `μ`, zero finiteness required!).

2. **Hopf–Garsia Maximal Ergodic Lemma (1937/1965)**:
   - `hopf_maximal_ergodic_lemma`: for ANY `MeasurePreserving f μ μ`, ANY `Integrable g μ`
     (`g : α → ℝ`), and ANY `N : ℕ` (no finiteness or `σ`-finiteness assumed!),
     `0 ≤ ∫ x in {x | ∃ k ∈ Finset.Icc 1 N, 0 < birkhoffSum f g k x}, g x ∂μ`.
   - `hopf_maximal_ergodic_sup`: monotone exhaustion `N → ∞` via DCT.
   - `maximal_ergodic_weak_one_one`: weak `(1, 1)` maximal inequality for `[IsFiniteMeasure μ]`.

3. **Birkhoff–Khinchin Pointwise & `L¹` Ergodic Theorem (1931)**:
   - `birkhoff_ergodic_pointwise_and_l1`: for ANY `[MeasurableSpace α]`, `[IsFiniteMeasure μ]`,
     `MeasurePreserving f μ μ`, and `Integrable g μ`, produces `gStar : α → ℝ` with:
     (a) `Integrable gStar μ`, (b) `gStar ∘ f =ᵐ[μ] gStar`,
     (c) `∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f g n x) atTop (𝓝 (gStar x))`,
     (d) `Tendsto (fun n ↦ ∫ x, |birkhoffAverage ℝ f g n x - gStar x| ∂μ) atTop (𝓝 0)`,
     (e) `∀ A, MeasurableSet A → f ⁻¹' A = A → ∫ x in A, gStar x ∂μ = ∫ x in A, g x ∂μ`.
   - `birkhoff_ergodic_ae_const`: for `[IsProbabilityMeasure μ]` and `Ergodic f μ`,
     `∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f g n x) atTop (𝓝 (∫ y, g y ∂μ))`.
   - `birkhoff_ergodic_ae_const_complex`: complex-valued corollary for `g : α → ℂ`.

## References
* Existing keys in `docs/references.bib`: `kallenberg2021`, `brezis2011`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ComplexConjugate ComplexInnerProductSpace

namespace OptimizationDynamics.Foundations.MeasureTheory.BirkhoffErgodicTheorem

/-! ### Part 1: von Neumann Mean Ergodic Theorem (Arbitrary Contraction on Hilbert Space) -/

section VonNeumann

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- For any contraction `T : H →L[𝕜] H` (`‖T‖ ≤ 1`) on a complete Hilbert space `H`,
`ker (1 - T) = ker (1 - T†)`. Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 5 (Fixed points of Hilbert-space contractions)"]
theorem ker_id_sub_eq_ker_id_sub_adjoint {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) :
    LinearMap.ker (1 - T).toLinearMap = LinearMap.ker (1 - T.adjoint).toLinearMap := by
  have hsub : ∀ {S : H →L[𝕜] H}, ‖S‖ ≤ 1 →
      LinearMap.ker (1 - S).toLinearMap ≤ LinearMap.ker (1 - S.adjoint).toLinearMap := by
    intro S hS x hx
    have hSx : S x = x := (sub_eq_zero.mp (by simpa using hx)).symm
    have hSad : ‖S.adjoint x‖ ≤ ‖x‖ := by
      calc ‖S.adjoint x‖ ≤ ‖S.adjoint‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖S‖ * ‖x‖ := by rw [ContinuousLinearMap.adjoint.norm_map S]
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg _)
        _ = ‖x‖ := one_mul _
    have hsq : ‖S.adjoint x - x‖ ^ 2 ≤ 0 := by
      have hexp := norm_sub_sq (𝕜 := 𝕜) (S.adjoint x) x
      have hinn : inner 𝕜 (S.adjoint x) x = (‖x‖ : 𝕜) ^ 2 := by
        rw [ContinuousLinearMap.adjoint_inner_left, hSx, inner_self_eq_norm_sq_to_K]
      have hre : RCLike.re (inner 𝕜 (S.adjoint x) x) = ‖x‖ ^ 2 := by
        rw [hinn]; norm_cast
      nlinarith [hexp, hre, hSad, norm_nonneg (S.adjoint x), norm_nonneg x]
    have hz : S.adjoint x - x = 0 :=
      norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (S.adjoint x - x)]) (norm_nonneg _))
    change (1 - S.adjoint) x = 0
    simp [sub_eq_zero.mp hz]
  refine le_antisymm (hsub hT) ?_
  have hTa : ‖T.adjoint‖ ≤ 1 := by rw [ContinuousLinearMap.adjoint.norm_map T]; exact hT
  have h := hsub hTa
  rwa [ContinuousLinearMap.adjoint_adjoint] at h

/-- **von Neumann Mean Ergodic Theorem (1932)** for ANY contraction `T : H →L[𝕜] H` (`‖T‖ ≤ 1`)
on ANY complete Hilbert space `H` over `𝕜` (`ℝ` or `ℂ`):
`(n : 𝕜)⁻¹ • ∑ k ∈ Finset.range n, T^[k] x → K.starProjection x`,
where `K := LinearMap.ker (1 - T).toLinearMap` (automatically closed!). Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 5 (von Neumann mean ergodic theorem)"]
theorem von_neumann_mean_ergodic {T : H →L[𝕜] H} (hT : ‖T‖ ≤ 1) (x : H) :
    let K : Submodule 𝕜 H := LinearMap.ker (1 - T).toLinearMap
    letI : CompleteSpace K := (ContinuousLinearMap.isClosed_ker (1 - T)).completeSpace_coe
    letI : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
    Tendsto (fun n : ℕ ↦ (n : 𝕜)⁻¹ • ∑ k ∈ Finset.range n, T^[k] x) atTop
      (𝓝 (K.starProjection x)) := by
  intro K
  have hpow_le : ∀ (k : ℕ) (y : H), ‖T^[k] y‖ ≤ ‖y‖ := fun k y ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (ContinuousLinearMap.le_opNorm T _).trans
        ((mul_le_mul_of_nonneg_right hT (norm_nonneg _)).trans (by simpa using ih))
  let A : ℕ → H → H := fun n y ↦ (n : 𝕜)⁻¹ • ∑ k ∈ Finset.range n, T^[k] y
  have hA_sub : ∀ n y z, A n (y - z) = A n y - A n z := fun n y z ↦ by
    dsimp [A]
    have hlin : ∀ k, T^[k] (y - z) = T^[k] y - T^[k] z := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => simp [Function.iterate_succ_apply', ih, map_sub]
    simp_rw [hlin, Finset.sum_sub_distrib, smul_sub]
  have hA_le : ∀ n y, ‖A n y‖ ≤ ‖y‖ := fun n y ↦ by
    by_cases hn : n = 0
    · subst hn; simp [A]
    dsimp [A]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    calc ‖(n : 𝕜)⁻¹ • ∑ k ∈ Finset.range n, T^[k] y‖
        = (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, T^[k] y‖ := by
          rw [norm_smul, norm_inv, RCLike.norm_natCast]
      _ ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖T^[k] y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, ‖y‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpow_le k y) (by positivity)
      _ = ‖y‖ := by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
  -- Step 1: `Kᗮ = (range (1 - T)).topologicalClosure`.
  have hK_orth : Kᗮ = (LinearMap.range (1 - T).toLinearMap).topologicalClosure := by
    have hr : (LinearMap.range (1 - T).toLinearMap)ᗮ = K := by
      have hker : K = LinearMap.ker (1 - T.adjoint).toLinearMap :=
        ker_id_sub_eq_ker_id_sub_adjoint hT
      rw [hker]
      ext y; simp only [Submodule.mem_orthogonal, LinearMap.mem_range, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, forall_exists_index, forall_apply_eq_imp_iff]
      constructor
      · intro hy
        refine ext_inner_left 𝕜 fun z ↦ ?_
        have := hy z
        rw [sub_apply, one_apply_eq_self, inner_sub_right,
            ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
        simpa [sub_apply, one_apply_eq_self, inner_sub_left] using this
      · intro hy z
        have hsub : (1 - T.adjoint) y = 0 := hy
        have h0 : inner 𝕜 z ((1 - T.adjoint) y) = 0 := by rw [hsub, inner_zero_right]
        simpa [sub_apply, one_apply_eq_self,
          inner_sub_left, inner_sub_right, ContinuousLinearMap.adjoint_inner_right] using h0
    rw [← hr, Submodule.orthogonal_orthogonal_eq_closure]
  -- Step 2: `A n y → 0` for all `y ∈ range (1 - T)`, hence for all `y ∈ Kᗮ`.
  have hA_range : ∀ z : H, Tendsto (fun n ↦ A n ((1 - T) z)) atTop (𝓝 0) := fun z ↦ by
    have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, T^[k] ((1 - T) z) = z - T^[n] z := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hstep : T^[n] ((1 - T) z) = T^[n] z - T^[n + 1] z := by
          clear ih
          induction n with
          | zero => simp
          | succ m ihm =>
            rw [Function.iterate_succ_apply', ihm, map_sub,
                ← Function.iterate_succ_apply' T m z,
                ← Function.iterate_succ_apply' T (m + 1) z]
        rw [hstep]; abel
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖z‖ / ε)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ((le_max_right N 1).trans hn))
    have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_left N 1).trans hn)
    rw [dist_zero_right]
    dsimp [A]
    rw [htel n, norm_smul, norm_inv, RCLike.norm_natCast]
    calc (n : ℝ)⁻¹ * ‖z - T^[n] z‖
        ≤ (n : ℝ)⁻¹ * (‖z‖ + ‖T^[n] z‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * (2 * ‖z‖) :=
          mul_le_mul_of_nonneg_left (by linarith [hpow_le n z]) (by positivity)
      _ = 2 * ‖z‖ / (n : ℝ) := by rw [div_eq_inv_mul]
      _ < ε := by
          rw [div_lt_iff₀ hn_pos]
          have := (div_lt_iff₀ hε).mp (hN.trans_le hN_le)
          linarith
  have hA_orth : ∀ y ∈ Kᗮ, Tendsto (fun n ↦ A n y) atTop (𝓝 0) := fun y hy ↦ by
    rw [hK_orth] at hy
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨w, hw, hdw⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos hε)
    obtain ⟨z, rfl⟩ := hw
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hA_range z) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    calc ‖A n y‖ = ‖A n (y - (1 - T) z) + A n ((1 - T) z)‖ := by rw [hA_sub]; simp
      _ ≤ ‖A n (y - (1 - T) z)‖ + ‖A n ((1 - T) z)‖ := norm_add_le _ _
      _ ≤ ‖y - (1 - T) z‖ + ‖A n ((1 - T) z)‖ := by gcongr; exact hA_le n _
      _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using hdw)
          (by simpa [dist_zero_right] using hN n hn)
      _ = ε := add_halves ε
  -- Step 3: Decompose `x = K.starProjection x + (x - K.starProjection x)`.
  set p := K.starProjection x
  have hAp : ∀ n : ℕ, 1 ≤ n → A n p = p := fun n hn ↦ by
    have hTp : T p = p :=
      (sub_eq_zero.mp (show (1 - T) p = 0 from K.starProjection_apply_mem x)).symm
    have hpow : ∀ k, T^[k] p = p := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hTp]
    dsimp [A]
    simp_rw [hpow, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul 𝕜 n p, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]
  have hdiff_mem : x - p ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have ht_orth := hA_orth (x - p) hdiff_mem
  have hadd : Tendsto (fun n ↦ p + A n (x - p)) atTop (𝓝 p) := by
    simpa using tendsto_const_nhds.add ht_orth
  change Tendsto (fun n ↦ A n x) atTop (𝓝 p)
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsub := hA_sub n x p
  rw [hAp n hn] at hsub
  simp [hsub]

/-- **Koopman `L²` Mean Ergodic Theorem**: for ANY measurable space `α`, ANY measure `μ`
(no finiteness required!), and ANY `MeasurePreserving f μ μ`, the Cesàro averages of the
Koopman operator `U := (Lp.compMeasurePreservingₗᵢ ℂ f hf).toContinuousLinearMap` converge in
`L²(μ)` to the orthogonal projection onto the `U`-invariant subspace `ker (1 - U)`.
Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 10 (L^2 mean ergodic theorem)"]
theorem von_neumann_l2_ergodic {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → α} (hf : MeasurePreserving f μ μ) (g : Lp ℂ 2 μ) :
    let U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
      (Lp.compMeasurePreservingₗᵢ ℂ f hf).toContinuousLinearMap
    let K : Submodule ℂ (Lp ℂ 2 μ) := LinearMap.ker (1 - U).toLinearMap
    letI : CompleteSpace K := (ContinuousLinearMap.isClosed_ker (1 - U)).completeSpace_coe
    letI : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, U^[k] g) atTop
      (𝓝 (K.starProjection g)) := by
  intro U K
  have hU : ‖U‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound U zero_le_one fun x ↦ by
    change ‖Lp.compMeasurePreservingₗᵢ ℂ f hf x‖ ≤ 1 * ‖x‖
    rw [one_mul, LinearIsometry.norm_map]
  exact von_neumann_mean_ergodic hU g

end VonNeumann

/-! ### Part 2: Hopf–Garsia Maximal Ergodic Lemma (Arbitrary Measure `μ`) -/

section HopfMaximal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α}

private lemma integrable_comp_mp {g : α → ℝ} (hf : MeasurePreserving f μ μ)
    (hg : Integrable g μ) : Integrable (fun x ↦ g (f x)) μ :=
  (integrable_map_measure (hf.map_eq.symm ▸ hg.aestronglyMeasurable)
    hf.measurable.aemeasurable).mp (hf.map_eq.symm ▸ hg)

private lemma lintegral_comp_mp {φ : α → ℝ≥0∞} (hf : MeasurePreserving f μ μ)
    (hφ : AEMeasurable φ μ) : ∫⁻ x, φ (f x) ∂μ = ∫⁻ x, φ x ∂μ := by
  have h := MeasureTheory.lintegral_map' (μ := μ) (f := φ) (g := f)
    (hf.map_eq.symm ▸ hφ) hf.measurable.aemeasurable
  rw [hf.map_eq] at h
  exact h.symm

private lemma integral_comp_mp {φ : α → ℝ} (hf : MeasurePreserving f μ μ)
    (hφ : AEStronglyMeasurable φ μ) : ∫ x, φ (f x) ∂μ = ∫ x, φ x ∂μ := by
  have h := MeasureTheory.integral_map (μ := μ) (φ := f) (f := φ)
    hf.measurable.aemeasurable (hf.map_eq.symm ▸ hφ)
  rw [hf.map_eq] at h
  exact h.symm

/-- **Hopf's Maximal Ergodic Lemma (1937, Garsia's proof)** on an arbitrary measure space
`(α, μ)` (no finiteness or `σ`-finiteness assumed!): for any `MeasurePreserving f μ μ`,
any `Integrable g μ` (`g : α → ℝ`), and any `N : ℕ`:
`0 ≤ ∫ x in {x | ∃ k ∈ Finset.Icc 1 N, 0 < birkhoffSum f g k x}, g x ∂μ`. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 10 (Hopf maximal ergodic lemma)"]
theorem hopf_maximal_ergodic_lemma (hf : MeasurePreserving f μ μ)
    {g : α → ℝ} (hg : Integrable g μ) (N : ℕ) :
    0 ≤ ∫ x in {x | ∃ k ∈ Finset.Icc 1 N, 0 < birkhoffSum f g k x}, g x ∂μ := by
  let M : ℕ → α → ℝ := Nat.rec (fun _ ↦ 0) fun n prev x ↦ max (prev x) (birkhoffSum f g (n + 1) x)
  have hM_nonneg : ∀ n x, 0 ≤ M n x := fun n x ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (le_max_left _ _)
  have hM_le : ∀ n k, k ≤ n → ∀ x, birkhoffSum f g k x ≤ M n x := fun n ↦ by
    induction n with
    | zero =>
      intro k hk x
      have hk0 : k = 0 := by omega
      subst hk0; simp [M, birkhoffSum_zero_apply]
    | succ n ih =>
      intro k hk x
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact le_max_right _ _
      · exact (ih k (Nat.le_of_lt_succ hlt) x).trans (le_max_left _ _)
  have hM_ex : ∀ n x, M n x = 0 ∨ ∃ k ∈ Finset.Icc 1 n, M n x = birkhoffSum f g k x := fun n x ↦ by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rcases le_total (M n x) (birkhoffSum f g (n + 1) x) with h | h
      · exact Or.inr ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, max_eq_right h⟩
      · have hm : M (n + 1) x = M n x := max_eq_left h
        rcases ih with h0 | ⟨k, hk, hkeq⟩
        · exact Or.inl (hm.trans h0)
        · exact Or.inr ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
            (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ n)⟩, hm.trans hkeq⟩
  have hM_int : ∀ n, Integrable (M n) μ := fun n ↦ by
    have hsum_int : ∀ k, Integrable (birkhoffSum f g k) μ := fun k ↦ by
      have hj : ∀ j, Integrable (fun x ↦ g (f^[j] x)) μ :=
        fun j ↦ integrable_comp_mp (hf.iterate j) hg
      exact (integrable_finsetSum (Finset.range k) fun j _ ↦ hj j).congr
        (Eventually.of_forall fun x ↦ by simp [birkhoffSum])
    induction n with
    | zero => exact integrable_zero _ _ _
    | succ n ih => exact ih.sup (hsum_int (n + 1))
  let E : Set α := {x | ∃ k ∈ Finset.Icc 1 N, 0 < birkhoffSum f g k x}
  have hE_eq : E = {x | 0 < M N x} := by
    ext x; simp only [E, mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk, hpos⟩
      exact lt_of_lt_of_le hpos (hM_le N k (Finset.mem_Icc.mp hk).2 x)
    · intro hpos
      rcases hM_ex N x with h0 | ⟨k, hk, hkeq⟩
      · linarith
      · exact ⟨k, hk, hkeq ▸ hpos⟩
  have hE_null : NullMeasurableSet E μ := by
    rw [hE_eq]; exact nullMeasurableSet_lt aemeasurable_const (hM_int N).aemeasurable
  have hpt : ∀ x ∈ E, M N x - M N (f x) ≤ g x := fun x hx ↦ by
    rw [hE_eq] at hx
    change 0 < M N x at hx
    rcases hM_ex N x with h0 | ⟨k, hk, hkeq⟩
    · linarith
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
    have hj_le : j ≤ N := by have := (Finset.mem_Icc.mp hk).2; omega
    have hsplit : birkhoffSum f g (j + 1) x = g x + birkhoffSum f g j (f x) :=
      birkhoffSum_succ_apply' f g j x
    have hle : birkhoffSum f g j (f x) ≤ M N (f x) := hM_le N j hj_le (f x)
    linarith [hkeq, hsplit, hle]
  have hM_comp_int : Integrable (fun x ↦ M N (f x)) μ := integrable_comp_mp hf (hM_int N)
  have hM_eq_zero : ∀ x ∉ E, M N x = 0 := fun x hx ↦ by
    rw [hE_eq] at hx; exact le_antisymm (not_lt.mp hx) (hM_nonneg N x)
  have hI_M : ∫ x in E, M N x ∂μ = ∫ x, M N x ∂μ := by
    rw [← integral_indicator₀ hE_null]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ E <;> simp [hx, hM_eq_zero]
  have hI_sub : ∫ x in E, (M N x - M N (f x)) ∂μ ≤ ∫ x in E, g x ∂μ :=
    setIntegral_mono_on₀ ((hM_int N).sub hM_comp_int).integrableOn hg.integrableOn hE_null hpt
  rw [integral_sub (hM_int N).integrableOn hM_comp_int.integrableOn, hI_M] at hI_sub
  have hI_comp_le : ∫ x in E, M N (f x) ∂μ ≤ ∫ x, M N (f x) ∂μ :=
    setIntegral_le_integral hM_comp_int (Eventually.of_forall fun x ↦ hM_nonneg N (f x))
  have hI_inv : ∫ x, M N (f x) ∂μ = ∫ x, M N x ∂μ :=
    integral_comp_mp hf (hM_int N).aestronglyMeasurable
  linarith

/-- **Hopf's Maximal Ergodic Lemma (unbounded supremum version)** via DCT as `N → ∞`.
Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 10 (Hopf maximal ergodic lemma, supremum form)"]
theorem hopf_maximal_ergodic_sup (hf : MeasurePreserving f μ μ)
    {g : α → ℝ} (hg : Integrable g μ) :
    0 ≤ ∫ x in {x | ∃ k ≥ 1, 0 < birkhoffSum f g k x}, g x ∂μ := by
  let EN : ℕ → Set α := fun N ↦ {x | ∃ k ∈ Finset.Icc 1 N, 0 < birkhoffSum f g k x}
  let E : Set α := {x | ∃ k ≥ 1, 0 < birkhoffSum f g k x}
  have hEN_null : ∀ N, NullMeasurableSet (EN N) μ := fun N ↦ by
    have : EN N = ⋃ k ∈ Finset.Icc 1 N, {x | 0 < birkhoffSum f g k x} := by
      ext x; simp [EN]
    rw [this]
    refine Finset.nullMeasurableSet_biUnion _ fun k _ ↦ ?_
    have hsm : AEStronglyMeasurable (birkhoffSum f g k) μ := by
      have hj : ∀ j, AEStronglyMeasurable (fun x ↦ g (f^[j] x)) μ := fun j ↦
        hg.aestronglyMeasurable.comp_quasiMeasurePreserving (hf.iterate j).quasiMeasurePreserving
      refine (Finset.aestronglyMeasurable_sum (Finset.range k) fun j _ ↦ hj j).congr ?_
      exact Eventually.of_forall fun x ↦ by simp [birkhoffSum]
    exact nullMeasurableSet_lt aemeasurable_const hsm.aemeasurable
  have htend : Tendsto (fun N ↦ ∫ x, (EN N).indicator g x ∂μ) atTop
      (𝓝 (∫ x, E.indicator g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
      (fun N ↦ hg.aestronglyMeasurable.indicator₀ (hEN_null N)) hg.norm
      (fun N ↦ Eventually.of_forall fun x ↦ by by_cases hx : x ∈ EN N <;> simp [hx])
      (Eventually.of_forall fun x ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    by_cases hx : x ∈ E
    · obtain ⟨k, hk1, hpos⟩ := hx
      filter_upwards [eventually_ge_atTop k] with N hN
      have hmem : x ∈ EN N := ⟨k, Finset.mem_Icc.mpr ⟨hk1, hN⟩, hpos⟩
      simp [hmem, show x ∈ E from ⟨k, hk1, hpos⟩]
    · refine Eventually.of_forall fun N ↦ ?_
      have hnot : x ∉ EN N := fun ⟨k, hk, hp⟩ ↦ hx ⟨k, (Finset.mem_Icc.mp hk).1, hp⟩
      simp [hx, hnot]
  have hge : ∀ N, 0 ≤ ∫ x, (EN N).indicator g x ∂μ := fun N ↦ by
    rw [integral_indicator₀ (hEN_null N)]; exact hopf_maximal_ergodic_lemma hf hg N
  have hE_null : NullMeasurableSet E μ := by
    have : E = ⋃ N : ℕ, EN N := by
      ext x; simp only [E, EN, mem_ofPred_eq, mem_iUnion, Finset.mem_Icc]
      exact ⟨fun ⟨k, hk, hp⟩ ↦ ⟨k, k, ⟨hk, le_rfl⟩, hp⟩, fun ⟨_, k, ⟨hk, _⟩, hp⟩ ↦ ⟨k, hk, hp⟩⟩
    rw [this]; exact NullMeasurableSet.iUnion hEN_null
  rw [← integral_indicator₀ hE_null]
  exact ge_of_tendsto htend (Eventually.of_forall hge)

/-- **Weak `(1, 1)` Maximal Ergodic Inequality** on any finite measure space:
`a * μ.real {x | ∃ k ≥ 1, a < birkhoffAverage ℝ f g k x} ≤ ∫ x, max (g x) 0 ∂μ`.
Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 10 (Weak (1,1) maximal ergodic inequality)"]
theorem maximal_ergodic_weak_one_one [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ)
    {g : α → ℝ} (hg : Integrable g μ) {a : ℝ} (ha : 0 < a) :
    a * μ.real {x | ∃ k ≥ 1, a < birkhoffAverage ℝ f g k x} ≤ ∫ x, max (g x) 0 ∂μ := by
  have _ : 0 < a := ha
  let E : Set α := {x | ∃ k ≥ 1, a < birkhoffAverage ℝ f g k x}
  have hE_eq : E = {x | ∃ k ≥ 1, 0 < birkhoffSum f (g - fun _ ↦ a) k x} := by
    ext x; simp only [E, mem_ofPred_eq]
    constructor <;> rintro ⟨k, hk, hlt⟩ <;> refine ⟨k, hk, ?_⟩
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hs : birkhoffSum f (g - fun _ ↦ a) k x = birkhoffSum f g k x - (k : ℝ) * a := by
        simp [birkhoffSum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [birkhoffAverage, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ hk_pos] at hlt
      linarith [hs, hlt]
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hs : birkhoffSum f (g - fun _ ↦ a) k x = birkhoffSum f g k x - (k : ℝ) * a := by
        simp [birkhoffSum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [birkhoffAverage, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ hk_pos]
      linarith [hs, hlt]
  have hhopf := hopf_maximal_ergodic_sup hf (hg.sub (integrable_const a))
  rw [← hE_eq] at hhopf
  change 0 ≤ ∫ x in E, (g x - a) ∂μ at hhopf
  rw [integral_sub hg.integrableOn (integrable_const a).integrableOn,
      setIntegral_const, smul_eq_mul] at hhopf
  have hle : ∫ x in E, g x ∂μ ≤ ∫ x, max (g x) 0 ∂μ := by
    calc ∫ x in E, g x ∂μ
        ≤ ∫ x in E, max (g x) 0 ∂μ :=
          setIntegral_mono hg.integrableOn (hg.sup (integrable_const 0)).integrableOn
            fun x ↦ le_max_left _ _
      _ ≤ ∫ x, max (g x) 0 ∂μ :=
          setIntegral_le_integral (hg.sup (integrable_const 0))
            (Eventually.of_forall fun _ ↦ le_max_right _ _)
  linarith

/-! ### Part 3: Birkhoff–Khinchin Pointwise & `L¹` Ergodic Theorem (1931) -/

private lemma limsup_eq_of_affine_shift {a b : ℕ → ℝ} {c : ℝ}
    (hstep : ∀ n : ℕ, 1 ≤ n →
      a (n + 1) = ((n : ℝ) / (n + 1 : ℝ)) * b n + c / (n + 1 : ℝ)) :
    Filter.limsup (fun n : ℕ ↦ ((a n : ℝ) : EReal)) atTop =
    Filter.limsup (fun n : ℕ ↦ ((b n : ℝ) : EReal)) atTop := by
  have hle_iff : ∀ u : ℝ,
      ((u : ℝ) : EReal) < Filter.limsup (fun n : ℕ ↦ ((a n : ℝ) : EReal)) atTop ↔
      ((u : ℝ) : EReal) < Filter.limsup (fun n : ℕ ↦ ((b n : ℝ) : EReal)) atTop := by
    intro u
    have hchar : ∀ s : ℕ → ℝ,
        ((u : ℝ) : EReal) < Filter.limsup (fun n : ℕ ↦ ((s n : ℝ) : EReal)) atTop ↔
          ∃ v : ℝ, u < v ∧ ∃ᶠ n : ℕ in atTop, v < s n := fun s ↦ by
      constructor
      · intro hlt
        obtain ⟨w, hw1, hw2⟩ := EReal.exists_between_coe_real hlt
        obtain ⟨v, hv1, hv2⟩ := exists_between (EReal.coe_lt_coe_iff.mp hw1)
        refine ⟨v, hv1, ?_⟩
        by_contra hnf; rw [Filter.not_frequently] at hnf
        have hle : Filter.limsup (fun n : ℕ ↦ ((s n : ℝ) : EReal)) atTop ≤ ((v : ℝ) : EReal) :=
          Filter.limsup_le_of_le (by isBoundedDefault)
            (hnf.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr (not_lt.mp hn))
        exact not_lt_of_ge hle ((EReal.coe_lt_coe_iff.mpr hv2).trans hw2)
      · rintro ⟨v, huv, hfreq⟩
        have hle : ((v : ℝ) : EReal) ≤ Filter.limsup (fun n : ℕ ↦ ((s n : ℝ) : EReal)) atTop :=
          Filter.le_limsup_of_frequently_le (hfreq.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr hn.le)
            (by isBoundedDefault)
        exact (EReal.coe_lt_coe_iff.mpr huv).trans_le hle
    rw [hchar a, hchar b]
    have hshift : ∀ P : ℕ → Prop, (∃ᶠ n in atTop, P (n + 1)) ↔ ∃ᶠ n in atTop, P n := fun P ↦ by
      simp only [Filter.frequently_atTop]
      refine ⟨fun h N ↦ let ⟨n, hn, hP⟩ := h N; ⟨n + 1, by omega, hP⟩, fun h N ↦ ?_⟩
      obtain ⟨n, hn, hP⟩ := h (N + 1)
      exact ⟨n - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
    constructor
    · rintro ⟨v, huv, hfreq⟩
      let w : ℝ := (u + v) / 2
      have hwu : u < w := by dsimp [w]; linarith
      have hwv : w < v := by dsimp [w]; linarith
      refine ⟨w, hwu, ?_⟩
      have htend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / (n : ℝ)) * v - c / (n : ℝ)) atTop (𝓝 v) := by
        have h1 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
          have heq : (fun n : ℕ ↦ (n + 1 : ℝ) / (n : ℝ)) =ᶠ[atTop] fun n : ℕ ↦ 1 + (n : ℝ)⁻¹ := by
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hn0]
          simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.add
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr' heq.symm
        have h2 : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_const_nhds (x := c)).mul
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        simpa using (h1.mul_const v).sub h2
      have hev : ∀ᶠ n : ℕ in atTop, w < ((n + 1 : ℝ) / (n : ℝ)) * v - c / (n : ℝ) :=
        htend.eventually (lt_mem_nhds hwv)
      have hfreq' : ∃ᶠ n : ℕ in atTop, v < a (n + 1) := (hshift _).mpr hfreq
      exact (hfreq'.and_eventually (hev.and (eventually_ge_atTop 1))).mono
        fun n ⟨han, hwn, hn1⟩ ↦ by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have h1n : (n + 1 : ℝ) ≠ 0 := by positivity
          have hinv : b n = ((n + 1 : ℝ) / (n : ℝ)) * a (n + 1) - c / (n : ℝ) := by
            rw [hstep n hn1]; field_simp [hn0, h1n]; ring
          have hlt : ((n + 1 : ℝ) / (n : ℝ)) * v < ((n + 1 : ℝ) / (n : ℝ)) * a (n + 1) :=
            mul_lt_mul_of_pos_left han (by positivity)
          linarith
    · rintro ⟨v, huv, hfreq⟩
      let w : ℝ := (u + v) / 2
      have hwu : u < w := by dsimp [w]; linarith
      have hwv : w < v := by dsimp [w]; linarith
      refine ⟨w, hwu, ?_⟩
      have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) / (n + 1 : ℝ)) * v + c / (n + 1 : ℝ))
          atTop (𝓝 v) := by
        have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 1) := by
          have heq : (fun n : ℕ ↦ (n : ℝ) / (n + 1 : ℝ)) = fun n : ℕ ↦ 1 - (n + 1 : ℝ)⁻¹ := by
            funext n; have h1n : (n + 1 : ℝ) ≠ 0 := by positivity
            field_simp [h1n]; ring
          rw [heq]
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
        have h2 : Tendsto (fun n : ℕ ↦ c / (n + 1 : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := c)).mul
            (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
        simpa using (h1.mul_const v).add h2
      have hev : ∀ᶠ n : ℕ in atTop, w < ((n : ℝ) / (n + 1 : ℝ)) * v + c / (n + 1 : ℝ) :=
        htend.eventually (lt_mem_nhds hwv)
      exact (hshift _).mp <|
        (hfreq.and_eventually (hev.and (eventually_ge_atTop 1))).mono
          fun n ⟨hbn, hwn, hn1⟩ ↦ by
            have hlt : ((n : ℝ) / (n + 1 : ℝ)) * v < ((n : ℝ) / (n + 1 : ℝ)) * b n :=
              mul_lt_mul_of_pos_left hbn (by positivity)
            linarith [hstep n hn1]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt_imp_le_of_dense fun z hz ↦ ?_
    induction z with
    | bot => exact bot_le
    | top => exact absurd hz not_top_lt
    | coe r => exact ((hle_iff r).mp hz).le
  · refine le_of_forall_lt_imp_le_of_dense fun z hz ↦ ?_
    induction z with
    | bot => exact bot_le
    | top => exact absurd hz not_top_lt
    | coe r => exact ((hle_iff r).mpr hz).le

omit [MeasurableSpace α] in
private lemma birkhoffAverage_limsup_comp (f : α → α) (g : α → ℝ) (x : α) :
    Filter.limsup (fun n : ℕ ↦ ((birkhoffAverage ℝ f g n x : ℝ) : EReal)) atTop =
    Filter.limsup (fun n : ℕ ↦ ((birkhoffAverage ℝ f g n (f x) : ℝ) : EReal)) atTop :=
  limsup_eq_of_affine_shift (c := g x) fun n hn ↦ by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    simp only [birkhoffAverage, smul_eq_mul, birkhoffSum_succ_apply', Nat.cast_add, Nat.cast_one]
    field_simp [hn0, hn1]; ring

omit [MeasurableSpace α] in
private lemma birkhoffAverage_liminf_comp (f : α → α) (g : α → ℝ) (x : α) :
    Filter.liminf (fun n : ℕ ↦ ((birkhoffAverage ℝ f g n x : ℝ) : EReal)) atTop =
    Filter.liminf (fun n : ℕ ↦ ((birkhoffAverage ℝ f g n (f x) : ℝ) : EReal)) atTop := by
  have hneg : ∀ y : α,
      Filter.liminf (fun n : ℕ ↦ ((birkhoffAverage ℝ f g n y : ℝ) : EReal)) atTop =
      -(Filter.limsup (fun n : ℕ ↦ ((birkhoffAverage ℝ f (-g) n y : ℝ) : EReal)) atTop) :=
    fun y ↦ by
      have heq : (fun n : ℕ ↦ ((birkhoffAverage ℝ f (-g) n y : ℝ) : EReal)) =
          -(fun n : ℕ ↦ ((birkhoffAverage ℝ f g n y : ℝ) : EReal)) :=
        funext fun n ↦ by simp [birkhoffAverage, birkhoffSum_neg_apply]
      rw [heq, EReal.limsup_neg, neg_neg]
  rw [hneg x, hneg (f x), birkhoffAverage_limsup_comp f (-g) x]

private lemma birkhoff_ae_tendsto_core [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) {g : α → ℝ} (hg : Integrable g μ) :
    ∃ gStar : α → ℝ,
      Measurable gStar ∧
      Integrable gStar μ ∧
      (gStar ∘ f =ᵐ[μ] gStar) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f g n x) atTop (𝓝 (gStar x))) ∧
      (∀ {g₀ : α → ℝ}, g =ᵐ[μ] g₀ → ∀ᵐ x ∂μ, gStar x =
        (Filter.limsup (fun n : ℕ ↦ ((birkhoffAverage ℝ f g₀ n x : ℝ) : EReal)) atTop).toReal) := by
  set g' : α → ℝ := hg.aestronglyMeasurable.mk g
  have hg'_m : Measurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_eq : g =ᵐ[μ] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hg'_int : Integrable g' μ := hg.congr hg_eq
  have havg_ae : ∀ n : ℕ, birkhoffAverage ℝ f g n =ᵐ[μ] birkhoffAverage ℝ f g' n := fun n ↦ by
    have hall : ∀ k, (fun x ↦ g (f^[k] x)) =ᵐ[μ] fun x ↦ g' (f^[k] x) := fun k ↦
      (hf.iterate k).quasiMeasurePreserving.ae_eq_comp hg_eq
    have hfin : ∀ᵐ x ∂μ, ∀ k ∈ Finset.range n, g (f^[k] x) = g' (f^[k] x) :=
      (Finset.eventually_all _).mpr fun k _ ↦ hall k
    filter_upwards [hfin] with x hx
    simp only [birkhoffAverage, birkhoffSum, Finset.sum_congr rfl hx]
  have havg_all_ae : ∀ᵐ x ∂μ, ∀ n : ℕ,
      birkhoffAverage ℝ f g n x = birkhoffAverage ℝ f g' n x :=
    ae_all_iff.mpr havg_ae
  let A : ℕ → α → ℝ := fun n x ↦ birkhoffAverage ℝ f g' n x
  have hA_m : ∀ n, Measurable (A n) := fun n ↦ by
    change Measurable (fun x ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g' (f^[k] x))
    exact measurable_const.mul
      (Finset.measurable_sum _ fun k _ ↦ hg'_m.comp (hf.measurable.iterate k))
  let L_sup : α → EReal := fun x ↦ Filter.limsup (fun n : ℕ ↦ ((A n x : ℝ) : EReal)) atTop
  let L_inf : α → EReal := fun x ↦ Filter.liminf (fun n : ℕ ↦ ((A n x : ℝ) : EReal)) atTop
  have hLsup_m : Measurable L_sup :=
    Measurable.limsup fun n ↦ continuous_coe_real_ereal.measurable.comp (hA_m n)
  have hLinf_m : Measurable L_inf :=
    Measurable.liminf fun n ↦ continuous_coe_real_ereal.measurable.comp (hA_m n)
  have hLsup_inv : ∀ x, L_sup (f x) = L_sup x := fun x ↦
    (birkhoffAverage_limsup_comp f g' x).symm
  have hLinf_inv : ∀ x, L_inf (f x) = L_inf x := fun x ↦
    (birkhoffAverage_liminf_comp f g' x).symm
  have hosc_zero : ∀ a b : ℚ, a < b →
      μ {x | L_inf x < ((a : ℝ) : EReal) ∧ ((b : ℝ) : EReal) < L_sup x} = 0 := by
    intro a b hab
    set E : Set α := {x | L_inf x < ((a : ℝ) : EReal) ∧ ((b : ℝ) : EReal) < L_sup x}
    have hE_m : MeasurableSet E :=
      (measurableSet_lt hLinf_m measurable_const).inter
        (measurableSet_lt measurable_const hLsup_m)
    have hE_inv : f ⁻¹' E = E := by ext x; simp [E, hLinf_inv x, hLsup_inv x]
    have hmpE : MeasurePreserving f (μ.restrict E) (μ.restrict E) :=
      ⟨hf.measurable, by
        ext s hs
        rw [Measure.map_apply hf.measurable hs,
            Measure.restrict_apply (hf.measurable hs),
            Measure.restrict_apply hs,
            show f ⁻¹' s ∩ E = f ⁻¹' (s ∩ E) by rw [preimage_inter, hE_inv],
            hf.measure_preimage (hs.inter hE_m).nullMeasurableSet]⟩
    have hE_sub_hi : E ⊆ {x | ∃ k ≥ 1, 0 < birkhoffSum f (g' - fun _ ↦ (b : ℝ)) k x} :=
      fun x hx ↦ by
        by_contra hno
        simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hno
        have hle : L_sup x ≤ ((b : ℝ) : EReal) :=
          Filter.limsup_le_of_le (by isBoundedDefault) (by
            filter_upwards [eventually_ge_atTop 1] with k hk
            rw [EReal.coe_le_coe_iff]
            have hsk := hno k hk
            have hs : birkhoffSum f (g' - fun _ ↦ (b : ℝ)) k x =
                birkhoffSum f g' k x - (k : ℝ) * (b : ℝ) := by
              simp [birkhoffSum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
            change (k : ℝ)⁻¹ * birkhoffSum f g' k x ≤ (b : ℝ)
            rw [inv_mul_eq_div, div_le_iff₀ hk_pos]; linarith)
        exact not_lt_of_ge hle hx.2
    have hE_sub_lo : E ⊆ {x | ∃ k ≥ 1, 0 < birkhoffSum f ((fun _ ↦ (a : ℝ)) - g') k x} :=
      fun x hx ↦ by
        by_contra hno
        simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hno
        have hge : ((a : ℝ) : EReal) ≤ L_inf x :=
          Filter.le_liminf_of_le (by isBoundedDefault) (by
            filter_upwards [eventually_ge_atTop 1] with k hk
            rw [EReal.coe_le_coe_iff]
            have hsk := hno k hk
            have hs : birkhoffSum f ((fun _ ↦ (a : ℝ)) - g') k x =
                (k : ℝ) * (a : ℝ) - birkhoffSum f g' k x := by
              simp [birkhoffSum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
            change (a : ℝ) ≤ (k : ℝ)⁻¹ * birkhoffSum f g' k x
            rw [inv_mul_eq_div, le_div_iff₀ hk_pos]; linarith)
        exact not_lt_of_ge hge hx.1
    have hhi_eq : {x | ∃ k ≥ 1, 0 < birkhoffSum f (g' - fun _ ↦ (b : ℝ)) k x} =ᵐ[μ.restrict E]
        univ := ae_eq_univ.mpr (by
      rw [Measure.restrict_apply' hE_m]
      exact measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ hx1 (hE_sub_hi hx2)) measure_empty)
    have hlo_eq : {x | ∃ k ≥ 1, 0 < birkhoffSum f ((fun _ ↦ (a : ℝ)) - g') k x} =ᵐ[μ.restrict E]
        univ := ae_eq_univ.mpr (by
      rw [Measure.restrict_apply' hE_m]
      exact measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ hx1 (hE_sub_lo hx2)) measure_empty)
    have hI_hi := hopf_maximal_ergodic_sup hmpE
      (hg'_int.sub (integrable_const (b : ℝ))).integrableOn
    have hI_lo := hopf_maximal_ergodic_sup hmpE
      ((integrable_const (a : ℝ)).sub hg'_int).integrableOn
    rw [setIntegral_congr_set hhi_eq, Measure.restrict_univ] at hI_hi
    change 0 ≤ ∫ x in E, (g' x - (b : ℝ)) ∂μ at hI_hi
    rw [integral_sub hg'_int.integrableOn (integrable_const (b : ℝ)).integrableOn,
        setIntegral_const, smul_eq_mul] at hI_hi
    rw [setIntegral_congr_set hlo_eq, Measure.restrict_univ] at hI_lo
    change 0 ≤ ∫ x in E, ((a : ℝ) - g' x) ∂μ at hI_lo
    rw [integral_sub (integrable_const (a : ℝ)).integrableOn hg'_int.integrableOn,
        setIntegral_const, smul_eq_mul] at hI_lo
    have hba : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (by exact_mod_cast hab)
    have hμ0 : μ.real E = 0 := le_antisymm (by nlinarith) ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff (μ E)).mp hμ0 |>.resolve_right (measure_ne_top μ E)
  have hlim_eq_ae : ∀ᵐ x ∂μ, L_inf x = L_sup x := by
    have hno_gap : ∀ᵐ x ∂μ, ∀ a b : ℚ, a < b →
        ¬ (L_inf x < ((a : ℝ) : EReal) ∧ ((b : ℝ) : EReal) < L_sup x) :=
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦
        if hab : a < b then
          (ae_iff.mpr (by simpa [not_not] using hosc_zero a b hab)).mono fun _ hx _ ↦ hx
        else Eventually.of_forall fun _ h ↦ absurd h hab
    filter_upwards [hno_gap] with x hx
    refine le_antisymm Filter.liminf_le_limsup ?_
    by_contra hlt; push Not at hlt
    obtain ⟨u, hu1, hu2⟩ := EReal.exists_between_coe_real hlt
    have hq1_ex : ∃ q₁ : ℚ, L_inf x < ((q₁ : ℝ) : EReal) ∧ (q₁ : ℝ) < u := by
      cases hli : L_inf x with
      | bot =>
        obtain ⟨q₁, _, hq₁_r⟩ := exists_rat_btwn (show u - 1 < u by linarith)
        exact ⟨q₁, EReal.bot_lt_coe _, hq₁_r⟩
      | top => rw [hli] at hu1; exact absurd hu1 not_top_lt
      | coe r =>
        rw [hli] at hu1
        obtain ⟨q₁, hq₁_l, hq₁_r⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp hu1)
        exact ⟨q₁, EReal.coe_lt_coe_iff.mpr hq₁_l, hq₁_r⟩
    have hq2_ex : ∃ q₂ : ℚ, u < (q₂ : ℝ) ∧ ((q₂ : ℝ) : EReal) < L_sup x := by
      cases hls : L_sup x with
      | bot => rw [hls] at hu2; exact absurd hu2 not_lt_bot
      | top =>
        obtain ⟨q₂, hq₂_l, _⟩ := exists_rat_btwn (show u < u + 1 by linarith)
        exact ⟨q₂, hq₂_l, EReal.coe_lt_top _⟩
      | coe r =>
        rw [hls] at hu2
        obtain ⟨q₂, hq₂_l, hq₂_r⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp hu2)
        exact ⟨q₂, hq₂_l, EReal.coe_lt_coe_iff.mpr hq₂_r⟩
    obtain ⟨q₁, hq1_gt, hq1_u⟩ := hq1_ex
    obtain ⟨q₂, hq2_u, hq2_lt⟩ := hq2_ex
    have hq12 : q₁ < q₂ := by exact_mod_cast hq1_u.trans hq2_u
    exact hx q₁ q₂ hq12 ⟨hq1_gt, hq2_lt⟩
  have hfin_ae : ∀ᵐ x ∂μ, L_sup x ≠ ⊤ ∧ L_sup x ≠ ⊥ := by
    have hbound : ∀ (m : ℕ), 1 ≤ m →
        μ {x | ∃ k ≥ 1, (m : ℝ) < birkhoffAverage ℝ f (fun y ↦ |g' y|) k x} ≤
          ENNReal.ofReal ((∫ y, |g' y| ∂μ) / (m : ℝ)) := fun m hm ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hweak := maximal_ergodic_weak_one_one hf hg'_int.abs hm_pos
      have hmax : ∀ y, max |g' y| 0 = |g' y| := fun y ↦ max_eq_left (abs_nonneg _)
      simp_rw [hmax] at hweak
      have hle : μ.real {x | ∃ k ≥ 1, (m : ℝ) < birkhoffAverage ℝ f (fun y ↦ |g' y|) k x} ≤
          (∫ y, |g' y| ∂μ) / (m : ℝ) := (le_div_iff₀ hm_pos).mpr (by linarith)
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal hle
    have hzero_t : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((∫ y, |g' y| ∂μ) / (m : ℝ)))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ (∫ y, |g' y| ∂μ) / (m : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := ∫ y, |g' y| ∂μ)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h0
    have htop0 : μ {x | L_sup x = ⊤} = 0 := by
      refine le_antisymm (ge_of_tendsto hzero_t ?_) bot_le
      filter_upwards [eventually_ge_atTop 1] with m hm
      refine (measure_mono ?_).trans (hbound m hm)
      intro x hx
      have hgt : ((m : ℝ) : EReal) < L_sup x := by rw [hx]; exact EReal.coe_lt_top _
      by_contra hno
      simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hno
      have hle : L_sup x ≤ ((m : ℝ) : EReal) :=
        Filter.limsup_le_of_le (by isBoundedDefault) (by
          filter_upwards [eventually_ge_atTop 1] with k hk
          rw [EReal.coe_le_coe_iff]
          have h2 : A k x ≤ birkhoffAverage ℝ f (fun y ↦ |g' y|) k x := by
            simp only [A, birkhoffAverage, smul_eq_mul, birkhoffSum]
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j _ ↦ le_abs_self _) (by positivity)
          exact h2.trans (hno k hk))
      exact not_lt_of_ge hle hgt
    have hbot0 : μ {x | L_sup x = ⊥} = 0 := by
      refine le_antisymm (ge_of_tendsto hzero_t ?_) bot_le
      filter_upwards [eventually_ge_atTop 1] with m hm
      refine (measure_mono ?_).trans (hbound m hm)
      intro x hx
      have hlt : L_sup x < ((-(m : ℝ) : ℝ) : EReal) := by rw [hx]; exact EReal.bot_lt_coe _
      by_contra hno
      simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hno
      have hge : ((-(m : ℝ) : ℝ) : EReal) ≤ L_sup x :=
        Filter.le_limsup_of_frequently_le ((by
          filter_upwards [eventually_ge_atTop 1] with k hk
          rw [EReal.coe_le_coe_iff]
          have h2 : -birkhoffAverage ℝ f (fun y ↦ |g' y|) k x ≤ A k x := by
            simp only [A, birkhoffAverage, smul_eq_mul, birkhoffSum, ← mul_neg,
              ← Finset.sum_neg_distrib]
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j _ ↦ neg_abs_le _) (by positivity)
          linarith [hno k hk] : ∀ᶠ k in atTop, _).frequently) (by isBoundedDefault)
      exact not_lt_of_ge hge hlt
    exact (ae_iff.mpr (by simpa [not_not] using htop0)).and
      (ae_iff.mpr (by simpa [not_not] using hbot0))
  have htoReal_m : Measurable EReal.toReal :=
    measurable_of_Ioi fun a ↦ by
      have heq : EReal.toReal ⁻¹' Ioi a =
          (Ioo ((a : ℝ) : EReal) ⊤) ∪ (if a < 0 then {⊥, ⊤} else ∅) := by
        ext z; cases z <;> split_ifs <;> simp <;> linarith
      rw [heq]
      exact measurableSet_Ioo.union (by split_ifs <;> simp)
  let gStar : α → ℝ := fun x ↦ (L_sup x).toReal
  have hgStar_m : Measurable gStar := htoReal_m.comp hLsup_m
  have hgStar_inv : gStar ∘ f =ᵐ[μ] gStar :=
    Eventually.of_forall fun x ↦ by simp [gStar, hLsup_inv x]
  have hae_conv_g' : ∀ᵐ x ∂μ, Tendsto (fun n ↦ A n x) atTop (𝓝 (gStar x)) := by
    filter_upwards [hlim_eq_ae, hfin_ae] with x hEq ⟨hnt, hnb⟩
    have ht_er : Tendsto (fun n ↦ ((A n x : ℝ) : EReal)) atTop (𝓝 (L_sup x)) :=
      tendsto_of_liminf_eq_limsup hEq rfl
    have hcomp := (EReal.tendsto_toReal hnt hnb).comp ht_er
    simpa [gStar, Function.comp_def] using hcomp
  have hae_conv : ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f g n x) atTop (𝓝 (gStar x)) := by
    filter_upwards [hae_conv_g', havg_all_ae] with x hx heq
    exact hx.congr fun n ↦ (heq n).symm
  have hgStar_int : Integrable gStar μ := by
    have hAn_le : ∀ n : ℕ, ∫⁻ x, ‖A n x‖ₑ ∂μ ≤ ∫⁻ x, ‖g' x‖ₑ ∂μ := fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simp [A, birkhoffAverage]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hterm_m : ∀ k, AEMeasurable (fun x ↦ ‖g' (f^[k] x)‖ₑ) μ := fun k ↦
        (hg'_m.comp (hf.measurable.iterate k)).aemeasurable.enorm
      calc ∫⁻ x, ‖A n x‖ₑ ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖g' (f^[k] x)‖ₑ ∂μ :=
            lintegral_mono fun x ↦ by
              simp only [A, birkhoffAverage, birkhoffSum, smul_eq_mul, enorm_mul,
                Real.enorm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
              exact mul_le_mul_right (enorm_sum_le _ _) _
        _ = ENNReal.ofReal (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫⁻ x, ‖g' (f^[k] x)‖ₑ ∂μ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_finsetSum' _ fun k _ ↦ hterm_m k]
        _ = ENNReal.ofReal (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, ∫⁻ x, ‖g' x‖ₑ ∂μ := by
            congr 1; refine Finset.sum_congr rfl fun k _ ↦
              lintegral_comp_mp (hf.iterate k) hg'_m.aemeasurable.enorm
        _ = ∫⁻ x, ‖g' x‖ₑ ∂μ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
                ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
                inv_mul_cancel₀ hn_pos.ne', ENNReal.ofReal_one, one_mul]
    have hfat : ∫⁻ x, ‖gStar x‖ₑ ∂μ ≤ ∫⁻ x, ‖g' x‖ₑ ∂μ := by
      have hlim_ae : (fun x ↦ ‖gStar x‖ₑ) =ᵐ[μ]
          fun x ↦ Filter.liminf (fun n ↦ ‖A n x‖ₑ) atTop :=
        hae_conv_g'.mono fun x hx ↦ (continuous_enorm.tendsto _ |>.comp hx).liminf_eq.symm
      calc ∫⁻ x, ‖gStar x‖ₑ ∂μ
          = ∫⁻ x, Filter.liminf (fun n ↦ ‖A n x‖ₑ) atTop ∂μ := lintegral_congr_ae hlim_ae
        _ ≤ Filter.liminf (fun n ↦ ∫⁻ x, ‖A n x‖ₑ ∂μ) atTop :=
            lintegral_liminf_le fun n ↦ (hA_m n).enorm
        _ ≤ ∫⁻ x, ‖g' x‖ₑ ∂μ :=
            Filter.liminf_le_of_frequently_le' (Eventually.of_forall hAn_le).frequently
    exact ⟨hgStar_m.aestronglyMeasurable, lt_of_le_of_lt hfat hg'_int.hasFiniteIntegral⟩
  refine ⟨gStar, hgStar_m, hgStar_int, hgStar_inv, hae_conv, fun {g₀} hg₀ ↦ ?_⟩
  have havg0 : ∀ᵐ x ∂μ, ∀ n : ℕ, birkhoffAverage ℝ f g n x = birkhoffAverage ℝ f g₀ n x :=
    ae_all_iff.mpr fun n ↦ by
      have hfin : ∀ᵐ x ∂μ, ∀ k ∈ Finset.range n, g (f^[k] x) = g₀ (f^[k] x) :=
        (Finset.eventually_all _).mpr fun k _ ↦
          (hf.iterate k).quasiMeasurePreserving.ae_eq_comp hg₀
      filter_upwards [hfin] with x hx
      simp only [birkhoffAverage, birkhoffSum, Finset.sum_congr rfl hx]
  filter_upwards [havg_all_ae, havg0] with x h1 h2
  have heq : (fun n : ℕ ↦ ((A n x : ℝ) : EReal)) =
      fun n : ℕ ↦ ((birkhoffAverage ℝ f g₀ n x : ℝ) : EReal) :=
    funext fun n ↦ by rw [show A n x = birkhoffAverage ℝ f g n x from (h1 n).symm, h2 n]
  simp only [gStar, L_sup, heq]

/-- **Birkhoff–Khinchin Pointwise and `L¹` Ergodic Theorem (1931)**:
for ANY measurable space `α`, ANY finite measure `μ`, ANY `MeasurePreserving f μ μ`, and ANY
`Integrable g μ` (`g : α → ℝ`), there exists an `f`-invariant integrable limit `gStar : α → ℝ`
such that `birkhoffAverage ℝ f g n` converges to `gStar` both **`μ`-almost everywhere** and in
**`L¹(μ)`**, and `∫_A gStar = ∫_A g` on every measurable `f`-invariant set `A`.
Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 10 (Birkhoff pointwise ergodic theorem)"]
theorem birkhoff_ergodic_pointwise_and_l1 [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) {g : α → ℝ} (hg : Integrable g μ) :
    ∃ gStar : α → ℝ,
      Integrable gStar μ ∧
      (gStar ∘ f =ᵐ[μ] gStar) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f g n x) atTop (𝓝 (gStar x))) ∧
      Tendsto (fun n ↦ ∫ x, |birkhoffAverage ℝ f g n x - gStar x| ∂μ) atTop (𝓝 0) ∧
      (∀ A : Set α, MeasurableSet A → f ⁻¹' A = A →
        ∫ x in A, gStar x ∂μ = ∫ x in A, g x ∂μ) := by
  have havg_int : ∀ {φ : α → ℝ}, Integrable φ μ → ∀ n, Integrable (birkhoffAverage ℝ f φ n) μ :=
    fun {φ} hφ n ↦ by
      have hsum : Integrable (fun x ↦ ∑ k ∈ Finset.range n, φ (f^[k] x)) μ :=
        integrable_finsetSum _ fun k _ ↦ integrable_comp_mp (hf.iterate k) hφ
      change Integrable (fun x ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ (f^[k] x)) μ
      exact hsum.const_mul (n : ℝ)⁻¹
  obtain ⟨gStar, hgStar_m, hgStar_int, hgStar_inv, hae_conv, _⟩ := birkhoff_ae_tendsto_core hf hg
  have hfatou_bound : ∀ {φ φStar : α → ℝ}, Integrable φ μ → Measurable φStar →
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f φ n x) atTop (𝓝 (φStar x))) →
      Integrable φStar μ ∧ ∫ x, |φStar x| ∂μ ≤ ∫ x, |φ x| ∂μ :=
    fun {φ φStar} hφ hφS_m hconv ↦ by
      have hAn_le : ∀ n : ℕ, ∫⁻ x, ‖birkhoffAverage ℝ f φ n x‖ₑ ∂μ ≤ ∫⁻ x, ‖φ x‖ₑ ∂μ := fun n ↦ by
        by_cases hn : n = 0
        · subst hn; simp [birkhoffAverage]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hterm_m : ∀ k, AEMeasurable (fun x ↦ ‖φ (f^[k] x)‖ₑ) μ := fun k ↦
          (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving
            (hf.iterate k).quasiMeasurePreserving).enorm
        calc ∫⁻ x, ‖birkhoffAverage ℝ f φ n x‖ₑ ∂μ
            ≤ ∫⁻ x, ENNReal.ofReal (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖φ (f^[k] x)‖ₑ ∂μ :=
              lintegral_mono fun x ↦ by
                simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, enorm_mul,
                  Real.enorm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
                exact mul_le_mul_right (enorm_sum_le _ _) _
          _ = ENNReal.ofReal (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫⁻ x, ‖φ (f^[k] x)‖ₑ ∂μ := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                  lintegral_finsetSum' _ fun k _ ↦ hterm_m k]
          _ = ENNReal.ofReal (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, ∫⁻ x, ‖φ x‖ₑ ∂μ := by
              congr 1; refine Finset.sum_congr rfl fun k _ ↦
                lintegral_comp_mp (hf.iterate k) hφ.aestronglyMeasurable.enorm
          _ = ∫⁻ x, ‖φ x‖ₑ ∂μ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
                  ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
                  inv_mul_cancel₀ hn_pos.ne', ENNReal.ofReal_one, one_mul]
      have hfat : ∫⁻ x, ‖φStar x‖ₑ ∂μ ≤ ∫⁻ x, ‖φ x‖ₑ ∂μ := by
        have hlim_ae : (fun x ↦ ‖φStar x‖ₑ) =ᵐ[μ]
            fun x ↦ Filter.liminf (fun n ↦ ‖birkhoffAverage ℝ f φ n x‖ₑ) atTop :=
          hconv.mono fun x hx ↦ (continuous_enorm.tendsto _ |>.comp hx).liminf_eq.symm
        have hAn_m : ∀ n, AEMeasurable (fun x ↦ ‖birkhoffAverage ℝ f φ n x‖ₑ) μ :=
          fun n ↦ (havg_int hφ n).aestronglyMeasurable.enorm
        calc ∫⁻ x, ‖φStar x‖ₑ ∂μ
            = ∫⁻ x, Filter.liminf (fun n ↦ ‖birkhoffAverage ℝ f φ n x‖ₑ) atTop ∂μ :=
              lintegral_congr_ae hlim_ae
          _ ≤ Filter.liminf (fun n ↦ ∫⁻ x, ‖birkhoffAverage ℝ f φ n x‖ₑ ∂μ) atTop :=
              lintegral_liminf_le' hAn_m
          _ ≤ ∫⁻ x, ‖φ x‖ₑ ∂μ :=
              Filter.liminf_le_of_frequently_le' (Eventually.of_forall hAn_le).frequently
      have hφS_int : Integrable φStar μ :=
        ⟨hφS_m.aestronglyMeasurable, lt_of_le_of_lt hfat hφ.hasFiniteIntegral⟩
      refine ⟨hφS_int, ?_⟩
      have h1 := ofReal_integral_norm_eq_lintegral_enorm hφS_int
      have h2 := ofReal_integral_norm_eq_lintegral_enorm hφ
      rw [← h1, ← h2] at hfat
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).mp hfat
  have hL1 : Tendsto (fun n ↦ ∫ x, |birkhoffAverage ℝ f g n x - gStar x| ∂μ) atTop (𝓝 0) := by
    have htrunc_int : Tendsto (fun M : ℕ ↦
        ∫ x, |g x - max (-(M : ℝ)) (min (M : ℝ) (g x))| ∂μ) atTop (𝓝 0) := by
      have hmeas : ∀ M : ℕ, AEStronglyMeasurable
          (fun x ↦ |g x - max (-(M : ℝ)) (min (M : ℝ) (g x))|) μ := fun M ↦
        ((hg.aestronglyMeasurable.sub
          ((aestronglyMeasurable_const (b := -(M : ℝ))).sup
            ((aestronglyMeasurable_const (b := (M : ℝ))).inf hg.aestronglyMeasurable))).norm).congr
          (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
      have h := tendsto_integral_of_dominated_convergence (fun x ↦ 2 * |g x|)
        hmeas (hg.abs.const_mul 2)
        (fun M ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          have hle : |max (-(M : ℝ)) (min (M : ℝ) (g x))| ≤ |g x| := by
            have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
            rcases le_total (M : ℝ) (g x) with h1 | h1
            · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg hM0,
                  abs_of_nonneg (hM0.trans h1)]
              exact h1
            · rw [min_eq_right h1]
              rcases le_total (-(M : ℝ)) (g x) with h2 | h2
              · rw [max_eq_right h2]
              · rw [max_eq_left h2, abs_neg, abs_of_nonneg hM0, abs_of_nonpos (by linarith)]
                linarith
          linarith [abs_sub (g x) (max (-(M : ℝ)) (min (M : ℝ) (g x)))])
        (Eventually.of_forall fun x ↦ by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop (Nat.ceil |g x|)] with M hM
          have hbd : |g x| ≤ (M : ℝ) := (Nat.le_ceil |g x|).trans (by exact_mod_cast hM)
          rw [min_eq_right (abs_le.mp hbd).2, max_eq_right (abs_le.mp hbd).1, sub_self, abs_zero])
      rw [show (∫ _a : α, (0 : ℝ) ∂μ) = 0 from by simp] at h
      exact h
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := (htrunc_int.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).exists
    let gM : α → ℝ := fun x ↦ max (-(M : ℝ)) (min (M : ℝ) (g x))
    have hgM_bd : ∀ x, |gM x| ≤ (M : ℝ) := fun x ↦
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M])
        (min_le_left _ _)⟩
    have hgM_int : Integrable gM μ :=
      (integrable_const (M : ℝ)).mono'
        ((aestronglyMeasurable_const (b := -(M : ℝ))).sup
          ((aestronglyMeasurable_const (b := (M : ℝ))).inf hg.aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hgM_bd x)
    let rM : α → ℝ := fun x ↦ g x - gM x
    have hrM_int : Integrable rM μ := hg.sub hgM_int
    obtain ⟨gMStar, hgMStar_m, hgMStar_int, _, hgM_ae_lim, _⟩ :=
      birkhoff_ae_tendsto_core hf hgM_int
    have hAM_bd : ∀ n x, |birkhoffAverage ℝ f gM n x| ≤ (M : ℝ) := fun n x ↦ by
      by_cases hn : n = 0
      · subst hn; simp [birkhoffAverage]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [birkhoffAverage, smul_eq_mul, birkhoffSum, abs_mul,
        abs_of_pos (inv_pos.mpr hn_pos)]
      calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, gM (f^[k] x)|
          ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |gM (f^[k] x)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, (M : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hgM_bd _) (by positivity)
        _ = (M : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
    have hgMStar_bd : ∀ᵐ x ∂μ, |gMStar x| ≤ (M : ℝ) :=
      hgM_ae_lim.mono fun x hx ↦
        le_of_tendsto ((continuous_abs.tendsto _).comp hx) (Eventually.of_forall (hAM_bd · x))
    have hDCT : Tendsto (fun n ↦ ∫ x, |birkhoffAverage ℝ f gM n x - gMStar x| ∂μ) atTop (𝓝 0) := by
      have hmeas : ∀ n : ℕ, AEStronglyMeasurable
          (fun x ↦ |birkhoffAverage ℝ f gM n x - gMStar x|) μ := fun n ↦
        (((havg_int hgM_int n).aestronglyMeasurable.sub hgMStar_m.aestronglyMeasurable).norm).congr
          (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
      have h := tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * (M : ℝ))
        hmeas (integrable_const _)
        (fun n ↦ hgMStar_bd.mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          linarith [abs_sub (birkhoffAverage ℝ f gM n x) (gMStar x), hAM_bd n x])
        (hgM_ae_lim.mono fun x hx ↦ by
          have hs : Tendsto (fun n ↦ birkhoffAverage ℝ f gM n x - gMStar x) atTop (𝓝 (0 : ℝ)) :=
            by simpa using hx.sub_const (gMStar x)
          simpa [Function.comp_def] using (continuous_abs.tendsto (0 : ℝ)).comp hs)
      rw [show (∫ _a : α, (0 : ℝ) ∂μ) = 0 from by simp] at h
      exact h
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (hDCT.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))
    have hrM_lim : ∀ᵐ x ∂μ,
        Tendsto (fun n ↦ birkhoffAverage ℝ f rM n x) atTop (𝓝 (gStar x - gMStar x)) := by
      filter_upwards [hae_conv, hgM_ae_lim] with x hx1 hx2
      refine (hx1.sub hx2).congr fun n ↦ ?_
      simp [rM, birkhoffAverage, birkhoffSum, Finset.sum_sub_distrib, mul_sub]
    obtain ⟨hrS_int, hrS_le⟩ := hfatou_bound hrM_int (hgStar_m.sub hgMStar_m) hrM_lim
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    have hAn_int : Integrable (fun x ↦ |birkhoffAverage ℝ f g n x - gStar x|) μ :=
      ((havg_int hg n).sub hgStar_int).abs
    have hAM_int : Integrable (fun x ↦ |birkhoffAverage ℝ f gM n x - gMStar x|) μ :=
      ((havg_int hgM_int n).sub hgMStar_int).abs
    have hAr_int : Integrable (fun x ↦ |birkhoffAverage ℝ f rM n x|) μ :=
      (havg_int hrM_int n).abs
    have hAr_le : ∫ x, |birkhoffAverage ℝ f rM n x| ∂μ ≤ ∫ x, |rM x| ∂μ := by
      by_cases hn0 : n = 0
      · subst hn0; simp [birkhoffAverage, integral_nonneg fun _ ↦ abs_nonneg _]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hrk_int : ∀ k, Integrable (fun x ↦ |rM (f^[k] x)|) μ :=
        fun k ↦ (integrable_comp_mp (hf.iterate k) hrM_int).abs
      calc ∫ x, |birkhoffAverage ℝ f rM n x| ∂μ
          ≤ ∫ x, (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |rM (f^[k] x)| ∂μ :=
            integral_mono hAr_int
              ((integrable_finsetSum _ fun k _ ↦ hrk_int k).const_mul _)
              fun x ↦ by
                simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, abs_mul,
                  abs_of_pos (inv_pos.mpr hn_pos)]
                exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ∫ x, |rM (f^[k] x)| ∂μ := by
            rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hrk_int k]
        _ = (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, ∫ x, |rM x| ∂μ := by
            congr 1; refine Finset.sum_congr rfl fun k _ ↦
              integral_comp_mp (hf.iterate k) hrM_int.abs.aestronglyMeasurable
        _ = ∫ x, |rM x| ∂μ := by
            simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
    have hsplit_int :
        ∫ x, (|birkhoffAverage ℝ f gM n x - gMStar x| +
            |birkhoffAverage ℝ f rM n x| + |gStar x - gMStar x|) ∂μ =
        (∫ x, |birkhoffAverage ℝ f gM n x - gMStar x| ∂μ) +
            (∫ x, |birkhoffAverage ℝ f rM n x| ∂μ) + (∫ x, |gStar x - gMStar x| ∂μ) := by
      have h1 : Integrable (fun x ↦
          |birkhoffAverage ℝ f gM n x - gMStar x| + |birkhoffAverage ℝ f rM n x|) μ :=
        hAM_int.add hAr_int
      have h2 : Integrable (fun x ↦ |gStar x - gMStar x|) μ := hrS_int.abs
      rw [integral_add h1 h2, integral_add hAM_int hAr_int]
    calc ∫ x, |birkhoffAverage ℝ f g n x - gStar x| ∂μ
        ≤ ∫ x, (|birkhoffAverage ℝ f gM n x - gMStar x| +
            |birkhoffAverage ℝ f rM n x| + |gStar x - gMStar x|) ∂μ :=
          integral_mono hAn_int ((hAM_int.add hAr_int).add hrS_int.abs) fun x ↦ by
            have hsplit : birkhoffAverage ℝ f g n x - gStar x =
                (birkhoffAverage ℝ f gM n x - gMStar x) +
                birkhoffAverage ℝ f rM n x - (gStar x - gMStar x) := by
              have hadd : birkhoffAverage ℝ f g n x =
                  birkhoffAverage ℝ f gM n x + birkhoffAverage ℝ f rM n x := by
                simp [rM, birkhoffAverage, birkhoffSum, Finset.sum_sub_distrib, mul_sub]
              linarith
            rw [hsplit]
            calc |(birkhoffAverage ℝ f gM n x - gMStar x) +
                    birkhoffAverage ℝ f rM n x - (gStar x - gMStar x)|
                ≤ |(birkhoffAverage ℝ f gM n x - gMStar x) +
                    birkhoffAverage ℝ f rM n x| + |gStar x - gMStar x| := abs_sub _ _
              _ ≤ |birkhoffAverage ℝ f gM n x - gMStar x| +
                    |birkhoffAverage ℝ f rM n x| + |gStar x - gMStar x| := by
                  gcongr; exact abs_add_le _ _
      _ = (∫ x, |birkhoffAverage ℝ f gM n x - gMStar x| ∂μ) +
            (∫ x, |birkhoffAverage ℝ f rM n x| ∂μ) + (∫ x, |gStar x - gMStar x| ∂μ) :=
          hsplit_int
      _ < ε / 3 + ε / 3 + ε / 3 := by
          have hrS_le' : ∫ x, |gStar x - gMStar x| ∂μ ≤ ∫ x, |rM x| ∂μ := hrS_le
          linarith [hN n hn, hAr_le, hrS_le', hM]
      _ = ε := by ring
  -- Step 5: `∫_A gStar = ∫_A g` on every measurable `f`-invariant set `A`.
  refine ⟨gStar, hgStar_int, hgStar_inv, hae_conv, hL1, fun A_set hA_m hA_inv ↦ ?_⟩
  have hlim_A : Tendsto (fun n ↦ ∫ x in A_set, (birkhoffAverage ℝ f g n x - gStar x) ∂μ)
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hL1
    calc ‖∫ x in A_set, (birkhoffAverage ℝ f g n x - gStar x) ∂μ‖
        ≤ ∫ x in A_set, |birkhoffAverage ℝ f g n x - gStar x| ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, |birkhoffAverage ℝ f g n x - gStar x| ∂μ :=
          setIntegral_le_integral ((havg_int hg n).sub hgStar_int).abs
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
  have hconst_A : ∀ n : ℕ, 1 ≤ n →
      ∫ x in A_set, birkhoffAverage ℝ f g n x ∂μ = ∫ x in A_set, g x ∂μ := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmpA : MeasurePreserving f (μ.restrict A_set) (μ.restrict A_set) :=
      ⟨hf.measurable, by
        ext s hs
        rw [Measure.map_apply hf.measurable hs,
            Measure.restrict_apply (hf.measurable hs),
            Measure.restrict_apply hs,
            show f ⁻¹' s ∩ A_set = f ⁻¹' (s ∩ A_set) by rw [preimage_inter, hA_inv],
            hf.measure_preimage (hs.inter hA_m).nullMeasurableSet]⟩
    simp only [birkhoffAverage, smul_eq_mul, birkhoffSum]
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
      (integrable_comp_mp (hf.iterate k) hg).integrableOn]
    have hsum : ∑ k ∈ Finset.range n, ∫ x in A_set, g (f^[k] x) ∂μ =
        ∑ _k ∈ Finset.range n, ∫ x in A_set, g x ∂μ :=
      Finset.sum_congr rfl fun k _ ↦
        integral_comp_mp (hmpA.iterate k) hg.integrableOn.aestronglyMeasurable
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
  have hconst_ev : (fun n ↦ ∫ x in A_set, (birkhoffAverage ℝ f g n x - gStar x) ∂μ) =ᶠ[atTop]
      fun _ ↦ (∫ x in A_set, g x ∂μ) - (∫ x in A_set, gStar x ∂μ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [integral_sub (havg_int hg n).integrableOn hgStar_int.integrableOn, hconst_A n hn]
  have hzero : (∫ x in A_set, g x ∂μ) - (∫ x in A_set, gStar x ∂μ) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hconst_ev.symm) hlim_A
  linarith

/-- **Birkhoff Ergodic Theorem (Ergodic Case, `ℝ`)**: for any probability measure `μ`,
any `Ergodic f μ`, and any `Integrable g μ` (`g : α → ℝ`), time averages converge a.e. to the
space average `∫ y, g y ∂μ`. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 10 (Birkhoff ergodic theorem for ergodic maps)"]
theorem birkhoff_ergodic_ae_const [IsProbabilityMeasure μ]
    (hf : Ergodic f μ) {g : α → ℝ} (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f g n x) atTop (𝓝 (∫ y, g y ∂μ)) := by
  obtain ⟨gStar, hgS_int, hgS_inv, hae_conv, _, hI_eq⟩ :=
    birkhoff_ergodic_pointwise_and_l1 hf.toMeasurePreserving hg
  obtain ⟨c, hc⟩ := hf.ae_eq_const_of_ae_eq_comp_ae hgS_int.aestronglyMeasurable hgS_inv
  have hIc : c = ∫ y, g y ∂μ := by
    have h1 := hI_eq univ MeasurableSet.univ rfl
    simp only [Measure.restrict_univ] at h1
    rw [integral_congr_ae hc, show Function.const α c = fun _ ↦ c from rfl,
        integral_const, probReal_univ, one_smul] at h1
    exact h1
  subst hIc
  filter_upwards [hae_conv, hc] with x hx hxc
  have : gStar x = ∫ y, g y ∂μ := hxc
  rwa [this] at hx

/-- **Birkhoff Ergodic Theorem (Ergodic Case, `ℂ`)**: complex-valued corollary applying
`birkhoff_ergodic_ae_const` to real and imaginary parts. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 10 (Complex Birkhoff ergodic theorem)"]
theorem birkhoff_ergodic_ae_const_complex [IsProbabilityMeasure μ]
    (hf : Ergodic f μ) {g : α → ℂ} (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f g n x) atTop (𝓝 (∫ y, g y ∂μ)) := by
  have hre := birkhoff_ergodic_ae_const hf hg.re
  have him := birkhoff_ergodic_ae_const hf hg.im
  filter_upwards [hre, him] with x hrx hix
  have hcomb := (Complex.continuous_ofReal.tendsto _ |>.comp hrx).add
    ((Complex.continuous_ofReal.tendsto _ |>.comp hix).mul_const Complex.I)
  have hlim : ((∫ y, RCLike.re (g y) ∂μ : ℝ) : ℂ) +
      ((∫ y, RCLike.im (g y) ∂μ : ℝ) : ℂ) * Complex.I = ∫ y, g y ∂μ := by
    rw [← Complex.re_add_im (∫ y, g y ∂μ)]
    congr 1
    · exact congrArg Complex.ofReal (integral_re hg)
    · exact congrArg (· * Complex.I) (congrArg Complex.ofReal (integral_im hg))
  rw [hlim] at hcomb
  refine hcomb.congr fun n ↦ ?_
  simp only [Function.comp_apply, birkhoffAverage, birkhoffSum, Complex.real_smul]
  apply Complex.ext <;> simp [Complex.re_sum, Complex.im_sum]

/-- Non-breaking refinement of `birkhoff_ergodic_pointwise_and_l1` that also explicitly exposes
`Measurable gStar` in the existential conclusion. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 10 (Birkhoff pointwise ergodic theorem)"]
theorem birkhoff_ergodic_pointwise_and_l1_measurable [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) {g : α → ℝ} (hg : Integrable g μ) :
    ∃ gStar : α → ℝ,
      Measurable gStar ∧
      Integrable gStar μ ∧
      (gStar ∘ f =ᵐ[μ] gStar) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ f g n x) atTop (𝓝 (gStar x))) ∧
      Tendsto (fun n ↦ ∫ x, |birkhoffAverage ℝ f g n x - gStar x| ∂μ) atTop (𝓝 0) ∧
      (∀ A : Set α, MeasurableSet A → f ⁻¹' A = A →
        ∫ x in A, gStar x ∂μ = ∫ x in A, g x ∂μ) := by
  obtain ⟨g₀, hg₀_int, hg₀_inv, hg₀_ae, hg₀_l1, hg₀_set⟩ :=
    birkhoff_ergodic_pointwise_and_l1 hf hg
  let gStar : α → ℝ := hg₀_int.aestronglyMeasurable.mk g₀
  have hmk : g₀ =ᵐ[μ] gStar := hg₀_int.aestronglyMeasurable.ae_eq_mk
  have hgStar_m : Measurable gStar := hg₀_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  refine ⟨gStar, hgStar_m, hg₀_int.congr hmk, ?_, ?_, ?_, ?_⟩
  · exact (hf.quasiMeasurePreserving.ae_eq_comp hmk.symm).trans (hg₀_inv.trans hmk)
  · filter_upwards [hg₀_ae, hmk] with x hx heq
    rwa [← heq]
  · refine hg₀_l1.congr fun n ↦ integral_congr_ae ?_
    filter_upwards [hmk] with x hx
    rw [hx]
  · intro A hA hinv
    rw [← setIntegral_congr_ae hA (hmk.mono fun x hx _ ↦ hx)]
    exact hg₀_set A hA hinv

end HopfMaximal

end OptimizationDynamics.Foundations.MeasureTheory.BirkhoffErgodicTheorem
