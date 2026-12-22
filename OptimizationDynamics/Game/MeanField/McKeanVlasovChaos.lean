/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.MeanFieldInteractions
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.Peano
import Mathlib.Probability.Independence.Integration
import OptimizationDynamics.Meta.Provenance

/-!
# Sznitman propagation of chaos for nonlinear McKean–Vlasov interactions (`20.02`, `20.03`)

Builds on `MeanFieldInteractions` to prove the quantitative `O(1/√N)` propagation of chaos rate
for interacting `N`-particle systems with arbitrary separable real Banach state space `E`,
separable real Hilbert feature space `K`, non-additive Lipschitz mean-field interactions
`F(t, x, ∫ Φ(y) dμ(y))`, and arbitrary continuous `L²` forcing
(`sznitman_propagation_of_chaos_rate`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
open ProbabilityTheory OptimizationDynamics.HilbertLions OptimizationDynamics.McKeanVlasovFlow

namespace OptimizationDynamics.McKeanVlasovFlow

section ProductSpace

/-- Product probability measure `P₀^⊗N` on `Fin N → Ω₀` representing `N` i.i.d. particle seeds. -/
def piProbabilityMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : ProbabilityMeasure Ω₀)
    (N : ℕ) : ProbabilityMeasure (Fin N → Ω₀) :=
  ⟨Measure.pi fun _ : Fin N ↦ (P₀ : Measure Ω₀), inferInstance⟩

/-- Exact `1/N` empirical mean-square variance identity for i.i.d. Hilbert-valued `L²` variables.
-/
theorem iid_hilbert_empirical_variance {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : ProbabilityMeasure Ω₀) {N : ℕ} (hN : 0 < N)
    (Z : L2Variable Ω₀ P₀ K) :
    let m : K := ∫ ω₀, Z ω₀ ∂(P₀ : Measure Ω₀)
    ∫ ω : Fin N → Ω₀, ‖((N : ℝ)⁻¹ • ∑ j : Fin N, Z (ω j)) - m‖ ^ 2
        ∂(piProbabilityMeasure P₀ N : Measure (Fin N → Ω₀)) =
      (N : ℝ)⁻¹ * ∫ ω₀, ‖Z ω₀ - m‖ ^ 2 ∂(P₀ : Measure Ω₀) := by
  intro m
  set P := piProbabilityMeasure P₀ N
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hZ_int : Integrable (fun ω₀ ↦ Z ω₀ - m) (P₀ : Measure Ω₀) :=
    ((Lp.memLp Z).integrable one_le_two).sub (integrable_const m)
  have hZm_mem : MemLp (fun ω₀ ↦ Z ω₀ - m) 2 (P₀ : Measure Ω₀) :=
    (Lp.memLp Z).sub (memLp_const m)
  have hmp : ∀ j : Fin N,
      MeasurePreserving (Function.eval j) (P : Measure (Fin N → Ω₀)) (P₀ : Measure Ω₀) :=
    fun j ↦ measurePreserving_eval (fun _ : Fin N ↦ (P₀ : Measure Ω₀)) j
  have hmem_j : ∀ j : Fin N,
      MemLp (fun ω : Fin N → Ω₀ ↦ Z (ω j) - m) 2 (P : Measure (Fin N → Ω₀)) :=
    fun j ↦ hZm_mem.comp_measurePreserving (hmp j)
  have hint_jk : ∀ j k : Fin N,
      Integrable (fun ω : Fin N → Ω₀ ↦ ⟪Z (ω j) - m, Z (ω k) - m⟫)
        (P : Measure (Fin N → Ω₀)) := by
    intro j k
    have hmul : Integrable (fun ω : Fin N → Ω₀ ↦ ‖Z (ω j) - m‖ * ‖Z (ω k) - m‖)
        (P : Measure (Fin N → Ω₀)) :=
      (hmem_j j).norm.integrable_mul (hmem_j k).norm
    exact hmul.mono' ((hmem_j j).aestronglyMeasurable.inner (hmem_j k).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ norm_inner_le_norm _ _)
  have hindep : iIndepFun (fun (j : Fin N) (ω : Fin N → Ω₀) ↦ ω j)
      (P : Measure (Fin N → Ω₀)) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hint_off : ∀ j k : Fin N, j ≠ k →
      ∫ ω : Fin N → Ω₀, ⟪Z (ω j) - m, Z (ω k) - m⟫ ∂(P : Measure (Fin N → Ω₀)) = 0 := by
    intro j k hjk
    have hmean0 : ∀ l : Fin N,
        ∫ ω : Fin N → Ω₀, Z (ω l) - m ∂(P : Measure (Fin N → Ω₀)) = 0 := fun l ↦ by
      have h := integral_map (φ := Function.eval l) (f := fun ω₀ : Ω₀ ↦ Z ω₀ - m)
        (μ := (P : Measure (Fin N → Ω₀))) (hmp l).aemeasurable
        (by rw [(hmp l).map_eq]; exact hZ_int.1)
      rw [← h, (hmp l).map_eq,
        integral_sub ((Lp.memLp Z).integrable one_le_two) (integrable_const m)]
      simp [m]
    have hB : ∫ ω : Fin N → Ω₀, (innerSL ℝ (Z (ω j) - m)) (Z (ω k) - m)
          ∂(P : Measure (Fin N → Ω₀)) =
        (innerSL ℝ (∫ ω : Fin N → Ω₀, Z (ω j) - m ∂(P : Measure (Fin N → Ω₀))))
          (∫ ω : Fin N → Ω₀, Z (ω k) - m ∂(P : Measure (Fin N → Ω₀))) := by
      refine (hindep.indepFun hjk).integral_bilin_comp_comp
        (f := fun ω₀ : Ω₀ ↦ Z ω₀ - m) (g := fun ω₀ : Ω₀ ↦ Z ω₀ - m)
        (hmp j).aemeasurable (hmp k).aemeasurable ?_ ?_ (innerSL ℝ)
      · rwa [(hmp j).map_eq]
      · rwa [(hmp k).map_eq]
    simp only [innerSL_apply_apply, hmean0 j, hmean0 k, map_zero] at hB
    exact hB
  have hint_diag : ∀ j : Fin N,
      ∫ ω : Fin N → Ω₀, ⟪Z (ω j) - m, Z (ω j) - m⟫ ∂(P : Measure (Fin N → Ω₀)) =
        ∫ ω₀, ‖Z ω₀ - m‖ ^ 2 ∂(P₀ : Measure Ω₀) := fun j ↦ by
    simp_rw [real_inner_self_eq_norm_sq]
    have h_int : Integrable (fun ω₀ ↦ ‖Z ω₀ - m‖ ^ 2) (P₀ : Measure Ω₀) :=
      (hZm_mem.norm.integrable_mul hZm_mem.norm).congr (ae_of_all _ fun _ ↦ (sq _).symm)
    have h := integral_map (φ := Function.eval j) (f := fun ω₀ : Ω₀ ↦ ‖Z ω₀ - m‖ ^ 2)
      (μ := (P : Measure (Fin N → Ω₀))) (hmp j).aemeasurable
      (by rw [(hmp j).map_eq]; exact h_int.1)
    rw [← h, (hmp j).map_eq]
  have hrewrite : ∀ ω : Fin N → Ω₀,
      ‖((N : ℝ)⁻¹ • ∑ j : Fin N, Z (ω j)) - m‖ ^ 2 =
        (N : ℝ)⁻¹ ^ 2 * ∑ j : Fin N, ∑ k : Fin N, ⟪Z (ω j) - m, Z (ω k) - m⟫ := by
    intro ω
    have h1 : ((N : ℝ)⁻¹ • ∑ j : Fin N, Z (ω j)) - m =
        (N : ℝ)⁻¹ • ∑ j : Fin N, (Z (ω j) - m) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_sub, ← Nat.cast_smul_eq_nsmul ℝ N m, ← mul_smul, inv_mul_cancel₀ hN0, one_smul]
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)),
      mul_pow, ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ inner_sum _ _ _
  simp_rw [hrewrite]
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ hint_jk j k]
  have hsum : ∑ j : Fin N, ∫ ω : Fin N → Ω₀, ∑ k : Fin N, ⟪Z (ω j) - m, Z (ω k) - m⟫
        ∂(P : Measure (Fin N → Ω₀)) =
      (N : ℝ) * ∫ ω₀, ‖Z ω₀ - m‖ ^ 2 ∂(P₀ : Measure Ω₀) := by
    calc ∑ j : Fin N, ∫ ω : Fin N → Ω₀, ∑ k : Fin N, ⟪Z (ω j) - m, Z (ω k) - m⟫
            ∂(P : Measure (Fin N → Ω₀))
        = ∑ j : Fin N, ∑ k : Fin N, ∫ ω : Fin N → Ω₀, ⟪Z (ω j) - m, Z (ω k) - m⟫
            ∂(P : Measure (Fin N → Ω₀)) :=
          Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ hint_jk j k
      _ = ∑ j : Fin N, ∑ k : Fin N,
            (if k = j then ∫ ω₀, ‖Z ω₀ - m‖ ^ 2 ∂(P₀ : Measure Ω₀) else 0) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
            split_ifs with hkj
            · subst hkj; exact hint_diag k
            · exact hint_off j k (Ne.symm hkj)
      _ = ∑ _ : Fin N, ∫ ω₀, ‖Z ω₀ - m‖ ^ 2 ∂(P₀ : Measure Ω₀) :=
          Finset.sum_congr rfl fun j _ ↦ by simp
      _ = (N : ℝ) * ∫ ω₀, ‖Z ω₀ - m‖ ^ 2 ∂(P₀ : Measure Ω₀) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  field_simp

/-- Hilbert mean-variance optimality: centering at `m = E[Z]` minimizes `E[‖Z - c‖²]`,
bounding the empirical variance by `(1/N) E[‖Z - c‖²]` for any `c : K`. -/
theorem iid_hilbert_empirical_variance_le {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : ProbabilityMeasure Ω₀) {N : ℕ} (hN : 0 < N) (Z : L2Variable Ω₀ P₀ K) (c : K) :
    let m : K := ∫ ω₀, Z ω₀ ∂(P₀ : Measure Ω₀)
    ∫ ω : Fin N → Ω₀, ‖((N : ℝ)⁻¹ • ∑ j : Fin N, Z (ω j)) - m‖ ^ 2
        ∂(piProbabilityMeasure P₀ N : Measure (Fin N → Ω₀)) ≤
      (N : ℝ)⁻¹ * ∫ ω₀, ‖Z ω₀ - c‖ ^ 2 ∂(P₀ : Measure Ω₀) := by
  intro m
  rw [iid_hilbert_empirical_variance P₀ hN Z]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg N))
  have hZm_mem : MemLp (fun ω₀ ↦ Z ω₀ - m) 2 (P₀ : Measure Ω₀) :=
    (Lp.memLp Z).sub (memLp_const m)
  have hZc_mem : MemLp (fun ω₀ ↦ Z ω₀ - c) 2 (P₀ : Measure Ω₀) :=
    (Lp.memLp Z).sub (memLp_const c)
  have hsq_m : Integrable (fun ω₀ ↦ ‖Z ω₀ - m‖ ^ 2) (P₀ : Measure Ω₀) :=
    (hZm_mem.norm.integrable_mul hZm_mem.norm).congr (ae_of_all _ fun _ ↦ (sq _).symm)
  have hcross : Integrable (fun ω₀ ↦ 2 * ⟪Z ω₀ - m, m - c⟫) (P₀ : Measure Ω₀) := by
    have h1 : Integrable (fun ω₀ ↦ Z ω₀ - m) (P₀ : Measure Ω₀) :=
      ((Lp.memLp Z).integrable one_le_two).sub (integrable_const m)
    exact ((h1.norm.mul_const ‖m - c‖).const_mul 2).mono'
      (((h1.aestronglyMeasurable.inner aestronglyMeasurable_const).const_mul 2))
      (ae_of_all _ fun ω₀ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (Z ω₀ - m) (m - c)) zero_le_two)
  have hid : ∀ ω₀, ‖Z ω₀ - c‖ ^ 2 =
      (‖Z ω₀ - m‖ ^ 2 + 2 * ⟪Z ω₀ - m, m - c⟫) + ‖m - c‖ ^ 2 := fun ω₀ ↦ by
    have h : Z ω₀ - c = (Z ω₀ - m) + (m - c) := by abel
    rw [h, norm_add_sq_real]
  simp_rw [hid]
  have hmc_int : Integrable (fun ω₀ ↦ Z ω₀ - m) (P₀ : Measure Ω₀) :=
    ((Lp.memLp Z).integrable one_le_two).sub (integrable_const m)
  have hm0 : ∫ ω₀, (Z ω₀ - m) ∂(P₀ : Measure Ω₀) = 0 := by
    rw [integral_sub ((Lp.memLp Z).integrable one_le_two) (integrable_const m)]; simp [m]
  have hii : ∫ ω₀, ⟪Z ω₀ - m, m - c⟫ ∂(P₀ : Measure Ω₀) = 0 := by
    have hcomm : ∀ ω₀, ⟪Z ω₀ - m, m - c⟫ = ⟪m - c, Z ω₀ - m⟫ := fun ω₀ ↦ real_inner_comm _ _
    simp_rw [hcomm]
    rw [integral_inner hmc_int (m - c), hm0, inner_zero_right]
  rw [integral_add (f := fun ω₀ ↦ ‖Z ω₀ - m‖ ^ 2 + 2 * ⟪Z ω₀ - m, m - c⟫)
      (g := fun _ ↦ ‖m - c‖ ^ 2) (hsq_m.add hcross) (integrable_const _),
    integral_add (f := fun ω₀ ↦ ‖Z ω₀ - m‖ ^ 2) (g := fun ω₀ ↦ 2 * ⟪Z ω₀ - m, m - c⟫)
      hsq_m hcross,
    integral_const_mul, hii, mul_zero, add_zero, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  linarith [sq_nonneg ‖m - c‖]

end ProductSpace

section PropagationOfChaos

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Isometric embedding of a single-particle `L²(P₀; E)` random variable into the `i`-th
coordinate of the product space `L²(P₀^⊗N; E)`. -/
def coordPullbackₗᵢ {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : ProbabilityMeasure Ω₀)
    (N : ℕ) (i : Fin N) :
    L2Variable Ω₀ P₀ E →ₗᵢ[ℝ] L2Variable (Fin N → Ω₀) (piProbabilityMeasure P₀ N) E :=
  Lp.compMeasurePreservingₗᵢ ℝ (Function.eval i)
    (measurePreserving_eval (fun _ : Fin N ↦ (P₀ : Measure Ω₀)) i)

/-- Continuous linear embedding into the `i`-th coordinate of `L²(P₀^⊗N; E)`. -/
def coordPullback {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : ProbabilityMeasure Ω₀)
    (N : ℕ) (i : Fin N) :
    L2Variable Ω₀ P₀ E →L[ℝ] L2Variable (Fin N → Ω₀) (piProbabilityMeasure P₀ N) E :=
  (coordPullbackₗᵢ P₀ N i).toContinuousLinearMap

/-- Lift of a single-particle `L²(P₀; E)` variable to `N` i.i.d. copies in `L2ParticleSpace`. -/
def iidParticleLift {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : ProbabilityMeasure Ω₀) (N : ℕ) :
    L2Variable Ω₀ P₀ E →L[ℝ] L2ParticleSpace (Fin N → Ω₀) (piProbabilityMeasure P₀ N) E N :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦
      L2Variable (Fin N → Ω₀) (piProbabilityMeasure P₀ N) E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ coordPullback P₀ N i)

omit [MeasurableSpace E] [CompleteSpace E] in
theorem iidParticleLift_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : ProbabilityMeasure Ω₀)
    (N : ℕ) (Y : L2Variable Ω₀ P₀ E) (i : Fin N) :
    iidParticleLift P₀ N Y i = coordPullback P₀ N i Y := rfl

omit [MeasurableSpace E] [CompleteSpace E] in
theorem coordPullback_ae {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : ProbabilityMeasure Ω₀)
    (N : ℕ) (i : Fin N) (Y : L2Variable Ω₀ P₀ E) :
    (coordPullback P₀ N i Y : (Fin N → Ω₀) → E) =ᵐ[(piProbabilityMeasure P₀ N : Measure _)]
      fun ω ↦ Y (ω i) :=
  Lp.coeFn_compMeasurePreserving Y
    (measurePreserving_eval (fun _ : Fin N ↦ (P₀ : Measure Ω₀)) i)

variable [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]

omit [CompleteSpace E] [SecondCountableTopology E] [StandardBorelSpace E] in
theorem law_coordPullback {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : ProbabilityMeasure Ω₀)
    (N : ℕ) (i : Fin N) (Y : L2Variable Ω₀ P₀ E) :
    law (piProbabilityMeasure P₀ N) (coordPullback P₀ N i Y) = law P₀ Y :=
  law_compMeasurePreserving (piProbabilityMeasure P₀ N) P₀ (Function.eval i)
    (measurePreserving_eval (fun _ : Fin N ↦ (P₀ : Measure Ω₀)) i) Y

omit [CompleteSpace E] in
private theorem particle_vs_iid_drift_norm_le
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [SecondCountableTopology K]
    (Φ : E → K) (LΦ : ℝ≥0) (hΦ : LipschitzWith LΦ Φ)
    (F : ℝ → E → K → E) (LF : ℝ≥0)
    (hF : ∀ t x x' z z', ‖F t x z - F t x' z'‖ ≤ LF * (‖x - x'‖ + ‖z - z'‖))
    (hFt : ∀ x z, Continuous fun t ↦ F t x z)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : ProbabilityMeasure Ω₀)
    {N : ℕ} (hN : 0 < N) (s : ℝ) (Y₀ : L2Variable Ω₀ P₀ E) :
    let b := nonadditiveFeatureDrift (fun _ y ↦ Φ y) LΦ
      (fun _ _ y y' ↦ (hΦ.norm_sub_le y y').trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) LΦ.2)) F LF hF hFt
    (∀ i : Fin N,
      ‖(particleField (piProbabilityMeasure P₀ N) b hN s (iidParticleLift P₀ N Y₀)) i -
          coordPullback P₀ N i (b.lift P₀ s Y₀)‖ ≤
        (LF : ℝ) * (LΦ : ℝ) * ‖Y₀‖ / Real.sqrt N) ∧
    ‖particleField (piProbabilityMeasure P₀ N) b hN s (iidParticleLift P₀ N Y₀) -
        iidParticleLift P₀ N (b.lift P₀ s Y₀)‖ ≤
      (LF : ℝ) * (LΦ : ℝ) * ‖Y₀‖ := by
  intro b
  set P := piProbabilityMeasure P₀ N
  have hΦ_mem : MemLp (fun ω₀ ↦ Φ (Y₀ ω₀)) 2 (P₀ : Measure Ω₀) := by
    have hae : AEStronglyMeasurable (fun ω₀ ↦ Φ (Y₀ ω₀)) (P₀ : Measure Ω₀) :=
      hΦ.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable Y₀)
    let G : L2Variable Ω₀ P₀ ℝ := (Lp.memLp Y₀).norm.toLp (fun ω₀ ↦ ‖Y₀ ω₀‖)
    refine memLp_of_ae_le P₀ hae G (a := (LΦ : ℝ)) (c := ‖Φ 0‖) ?_
    filter_upwards [MemLp.coeFn_toLp (Lp.memLp Y₀).norm] with ω₀ hω₀
    have h1 := hΦ.norm_sub_le (Y₀ ω₀) 0
    rw [sub_zero] at h1
    have h2 := norm_sub_norm_le (Φ (Y₀ ω₀)) (Φ 0)
    have hnn : ‖Y₀ ω₀‖ ≤ ‖G ω₀‖ := by rw [hω₀]; exact Real.le_norm_self _
    have hL : (0 : ℝ) ≤ LΦ := LΦ.2
    nlinarith
  let Z : L2Variable Ω₀ P₀ K := hΦ_mem.toLp (fun ω₀ ↦ Φ (Y₀ ω₀))
  have hZ_ae : (Z : Ω₀ → K) =ᵐ[(P₀ : Measure Ω₀)] fun ω₀ ↦ Φ (Y₀ ω₀) :=
    MemLp.coeFn_toLp hΦ_mem
  have hZ_coord : ∀ j : Fin N,
      (fun ω : Fin N → Ω₀ ↦ Z (ω j)) =ᵐ[(P : Measure _)] fun ω ↦ Φ (Y₀ (ω j)) := fun j ↦
    (measurePreserving_eval (fun _ : Fin N ↦ (P₀ : Measure Ω₀))
      j).quasiMeasurePreserving.ae_eq_comp hZ_ae
  have hm_eq : ∫ ω₀, Z ω₀ ∂(P₀ : Measure Ω₀) =
      ∫ y : E, Φ y ∂((law P₀ Y₀).toProbabilityMeasure : Measure E) := by
    rw [integral_congr_ae hZ_ae, law_toMeasure,
      integral_map (Lp.aestronglyMeasurable Y₀).aemeasurable
        hΦ.continuous.aestronglyMeasurable]
  have hcomp : ∀ i : Fin N,
      ‖(particleField P b hN s (iidParticleLift P₀ N Y₀)) i -
          coordPullback P₀ N i (b.lift P₀ s Y₀)‖ ≤
        (LF : ℝ) * (LΦ : ℝ) * ‖Y₀‖ / Real.sqrt N := by
    intro i
    have hcoord_b : (coordPullback P₀ N i (b.lift P₀ s Y₀) : (Fin N → Ω₀) → E) =ᵐ[(P : Measure _)]
        fun ω ↦ b.toFun s (Y₀ (ω i)) (law P₀ Y₀) := by
      have h1 := coordPullback_ae P₀ N i (b.lift P₀ s Y₀)
      have h2 := (measurePreserving_eval (fun _ : Fin N ↦ (P₀ : Measure Ω₀))
        i).quasiMeasurePreserving.ae_eq_comp (b.lift_ae P₀ s Y₀)
      exact h1.trans h2
    have hcoord_Y : ∀ j : Fin N, ((iidParticleLift P₀ N Y₀ j :
          L2Variable (Fin N → Ω₀) P E) : (Fin N → Ω₀) → E) =ᵐ[(P : Measure _)]
        fun ω ↦ Y₀ (ω j) := fun j ↦ coordPullback_ae P₀ N j Y₀
    have hae : ∀ᵐ ω ∂(P : Measure _),
        ‖((particleField P b hN s (iidParticleLift P₀ N Y₀)) i -
            coordPullback P₀ N i (b.lift P₀ s Y₀)) ω‖ ^ 2 ≤
          (LF : ℝ) ^ 2 * ‖((N : ℝ)⁻¹ • ∑ j : Fin N, Z (ω j)) -
            ∫ ω₀, Z ω₀ ∂(P₀ : Measure Ω₀)‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub
          ((particleField P b hN s (iidParticleLift P₀ N Y₀)) i)
          (coordPullback P₀ N i (b.lift P₀ s Y₀)),
        particleField_ae P b hN s (iidParticleLift P₀ N Y₀) i,
        hcoord_b, ae_all_iff.2 hcoord_Y, ae_all_iff.2 hZ_coord] with ω w1 w2 w3 wY wZ
      rw [w1, Pi.sub_apply, w2, w3]
      have hemp_eq : empiricalW2 hN (fun j ↦ (iidParticleLift P₀ N Y₀ j) ω) =
          empiricalW2 hN (fun j ↦ Y₀ (ω j)) := by
        congr 1; funext j; exact wY j
      rw [hemp_eq]
      have h_int_emp : ∫ y : E, Φ y ∂((empiricalW2 hN
            fun j ↦ Y₀ (ω j)).toProbabilityMeasure : Measure E) =
          (N : ℝ)⁻¹ • ∑ j : Fin N, Z (ω j) := by
        rw [integral_empiricalW2 hN (fun j ↦ Y₀ (ω j)) hΦ.continuous.stronglyMeasurable]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ (wZ j).symm
      change ‖F s (iidParticleLift P₀ N Y₀ i ω) (∫ y, Φ y ∂((empiricalW2 hN
              fun j ↦ Y₀ (ω j)).toProbabilityMeasure : Measure E)) -
          F s (Y₀ (ω i)) (∫ y, Φ y ∂((law P₀ Y₀).toProbabilityMeasure : Measure E))‖ ^ 2 ≤ _
      rw [wY i, h_int_emp, ← hm_eq]
      have hFsub := hF s (Y₀ (ω i)) (Y₀ (ω i))
        ((N : ℝ)⁻¹ • ∑ j : Fin N, Z (ω j)) (∫ ω₀, Z ω₀ ∂(P₀ : Measure Ω₀))
      simp only [sub_self, norm_zero, zero_add] at hFsub
      calc ‖F s (Y₀ (ω i)) ((N : ℝ)⁻¹ • ∑ j : Fin N, Z (ω j)) -
            F s (Y₀ (ω i)) (∫ ω₀, Z ω₀ ∂(P₀ : Measure Ω₀))‖ ^ 2
          ≤ ((LF : ℝ) * ‖((N : ℝ)⁻¹ • ∑ j : Fin N, Z (ω j)) -
              ∫ ω₀, Z ω₀ ∂(P₀ : Measure Ω₀)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hFsub 2
        _ = (LF : ℝ) ^ 2 * ‖((N : ℝ)⁻¹ • ∑ j : Fin N, Z (ω j)) -
              ∫ ω₀, Z ω₀ ∂(P₀ : Measure Ω₀)‖ ^ 2 := mul_pow _ _ _
    have hint_L : Integrable (fun ω ↦
        ‖((particleField P b hN s (iidParticleLift P₀ N Y₀)) i -
            coordPullback P₀ N i (b.lift P₀ s Y₀)) ω‖ ^ 2) (P : Measure _) :=
      ((Lp.memLp _).norm.integrable_mul (Lp.memLp _).norm).congr
        (ae_of_all _ fun _ ↦ (sq _).symm)
    have hZ_emp_mem : MemLp (fun ω : Fin N → Ω₀ ↦
        ((N : ℝ)⁻¹ • ∑ j : Fin N, Z (ω j)) - ∫ ω₀, Z ω₀ ∂(P₀ : Measure Ω₀)) 2
        (P : Measure (Fin N → Ω₀)) := by
      have h1 : ∀ j : Fin N, MemLp (fun ω : Fin N → Ω₀ ↦ Z (ω j)) 2
          (P : Measure (Fin N → Ω₀)) := fun j ↦
        (Lp.memLp Z).comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin N ↦ (P₀ : Measure Ω₀)) j)
      have hsum_mem : MemLp (fun ω : Fin N → Ω₀ ↦ ∑ j : Fin N, Z (ω j)) 2
          (P : Measure (Fin N → Ω₀)) := by
        convert memLp_finsetSum' Finset.univ fun j _ ↦ h1 j using 1
        funext ω; simp
      exact (hsum_mem.const_smul (N : ℝ)⁻¹).sub (memLp_const _)
    have hint_R : Integrable (fun ω : Fin N → Ω₀ ↦
        (LF : ℝ) ^ 2 * ‖((N : ℝ)⁻¹ • ∑ j : Fin N, Z (ω j)) -
          ∫ ω₀, Z ω₀ ∂(P₀ : Measure Ω₀)‖ ^ 2) (P : Measure _) :=
      ((hZ_emp_mem.norm.integrable_mul hZ_emp_mem.norm).congr
        (ae_of_all _ fun _ ↦ (sq _).symm)).const_mul _
    have hsq_le : ‖(particleField P b hN s (iidParticleLift P₀ N Y₀)) i -
          coordPullback P₀ N i (b.lift P₀ s Y₀)‖ ^ 2 ≤
        ((LF : ℝ) * (LΦ : ℝ) * ‖Y₀‖ / Real.sqrt N) ^ 2 := by
      rw [l2_norm_sq_eq_integral]
      refine (integral_mono_ae hint_L hint_R hae).trans ?_
      rw [integral_const_mul]
      have hvar := iid_hilbert_empirical_variance_le P₀ hN Z (Φ 0)
      have hZ_bd : ∫ ω₀, ‖Z ω₀ - Φ 0‖ ^ 2 ∂(P₀ : Measure Ω₀) ≤ (LΦ : ℝ) ^ 2 * ‖Y₀‖ ^ 2 := by
        have hint_Zc : Integrable (fun ω₀ ↦ ‖Z ω₀ - Φ 0‖ ^ 2) (P₀ : Measure Ω₀) :=
          (((Lp.memLp Z).sub (memLp_const (Φ 0))).norm.integrable_mul
            ((Lp.memLp Z).sub (memLp_const (Φ 0))).norm).congr (ae_of_all _ fun _ ↦ (sq _).symm)
        have hint_Y : Integrable (fun ω₀ ↦ (LΦ : ℝ) ^ 2 * ‖Y₀ ω₀‖ ^ 2) (P₀ : Measure Ω₀) :=
          (((Lp.memLp Y₀).norm.integrable_mul (Lp.memLp Y₀).norm).congr
            (ae_of_all _ fun _ ↦ (sq _).symm)).const_mul _
        have hae_Z : ∀ᵐ ω₀ ∂(P₀ : Measure Ω₀),
            ‖Z ω₀ - Φ 0‖ ^ 2 ≤ (LΦ : ℝ) ^ 2 * ‖Y₀ ω₀‖ ^ 2 := by
          filter_upwards [hZ_ae] with ω₀ hω₀
          rw [hω₀]
          calc ‖Φ (Y₀ ω₀) - Φ 0‖ ^ 2
              ≤ ((LΦ : ℝ) * ‖Y₀ ω₀ - 0‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
                (hΦ.norm_sub_le (Y₀ ω₀) 0) 2
            _ = (LΦ : ℝ) ^ 2 * ‖Y₀ ω₀‖ ^ 2 := by rw [sub_zero, mul_pow]
        calc ∫ ω₀, ‖Z ω₀ - Φ 0‖ ^ 2 ∂(P₀ : Measure Ω₀)
            ≤ ∫ ω₀, (LΦ : ℝ) ^ 2 * ‖Y₀ ω₀‖ ^ 2 ∂(P₀ : Measure Ω₀) :=
              integral_mono_ae hint_Zc hint_Y hae_Z
          _ = (LΦ : ℝ) ^ 2 * ‖Y₀‖ ^ 2 := by
              rw [integral_const_mul, l2_norm_sq_eq_integral]
      have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg N)
      have hcomb := hvar.trans (mul_le_mul_of_nonneg_left hZ_bd hN0)
      have hLF0 : (0 : ℝ) ≤ (LF : ℝ) ^ 2 := sq_nonneg _
      refine (mul_le_mul_of_nonneg_left hcomb hLF0).trans_eq ?_
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg N), mul_pow, mul_pow, inv_eq_one_div]
      ring
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) hsq_le
  refine ⟨hcomp, le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_⟩
  rw [PiLp.norm_sq_eq_of_L2]
  have hsq_sum : ∑ i : Fin N, ‖((particleField P b hN s (iidParticleLift P₀ N Y₀) -
        iidParticleLift P₀ N (b.lift P₀ s Y₀))).ofLp i‖ ^ 2 ≤
      ∑ _ : Fin N, ((LF : ℝ) * (LΦ : ℝ) * ‖Y₀‖ / Real.sqrt N) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ by
      simpa [WithLp.ofLp_sub, Pi.sub_apply, iidParticleLift_apply] using
        pow_le_pow_left₀ (norm_nonneg _) (hcomp i) 2
  refine hsq_sum.trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg N)]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  field_simp

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem norm_particleField_coord_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (b : LipschitzDrift E) {N : ℕ} (hN : 0 < N) (τ : ℝ)
    (X Y : L2ParticleSpace Ω P E N) (i : Fin N) :
    ‖(particleField P b hN τ X) i - (particleField P b hN τ Y) i‖ ≤
      (b.lip : ℝ) * ‖X i - Y i‖ + (b.lip : ℝ) * ‖X - Y‖ / Real.sqrt N := by
  let f₁ : Ω → ℝ := fun ω ↦ (b.lip : ℝ) * ‖(X i - Y i) ω‖
  let f₂ : Ω → ℝ := fun ω ↦
    (b.lip : ℝ) * Real.sqrt ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖(X j - Y j) ω‖ ^ 2)
  have hf₁_mem : MemLp f₁ 2 (P : Measure Ω) := ((Lp.memLp (X i - Y i)).norm).const_mul (b.lip : ℝ)
  have hint_comp : ∀ j : Fin N, Integrable (fun ω ↦ ‖(X j - Y j) ω‖ ^ 2) (P : Measure Ω) := fun j ↦
    ((Lp.memLp _).norm.integrable_mul (Lp.memLp _).norm).congr (ae_of_all _ fun _ ↦ (sq _).symm)
  have hf₂_ae_sq : ∀ᵐ ω ∂(P : Measure Ω), f₂ ω ^ 2 =
      (b.lip : ℝ) ^ 2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖(X j - Y j) ω‖ ^ 2) :=
    ae_of_all _ fun ω ↦ by
      simp only [f₂, mul_pow, Real.sq_sqrt (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  have hf₂_sq_int : Integrable (fun ω ↦ f₂ ω ^ 2) (P : Measure Ω) :=
    (((integrable_finsetSum _ fun j _ ↦ hint_comp j).const_mul _).const_mul _).congr
      (hf₂_ae_sq.mono fun _ h ↦ h.symm)
  have hf₂_aesm : AEStronglyMeasurable f₂ (P : Measure Ω) := by
    have hsum : AEStronglyMeasurable (fun ω ↦ ∑ j : Fin N, ‖(X j - Y j) ω‖ ^ 2) (P : Measure Ω) :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (Lp.aestronglyMeasurable (X j - Y j)).norm.pow 2
    exact (Real.continuous_sqrt.comp_aestronglyMeasurable (hsum.const_mul (N : ℝ)⁻¹)).const_mul
      (b.lip : ℝ)
  have hf₂_mem : MemLp f₂ 2 (P : Measure Ω) := (memLp_two_iff_integrable_sq hf₂_aesm).2 hf₂_sq_int
  have hae_le : ∀ᵐ ω ∂(P : Measure Ω),
      ‖((particleField P b hN τ X) i - (particleField P b hN τ Y) i) ω‖ ≤ ‖(f₁ + f₂) ω‖ := by
    have hsub_all : ∀ j : Fin N, ∀ᵐ ω ∂(P : Measure Ω),
        ((X j - Y j : L2Variable Ω P E) : Ω → E) ω = X j ω - Y j ω := fun j ↦ Lp.coeFn_sub _ _
    filter_upwards [Lp.coeFn_sub ((particleField P b hN τ X) i) ((particleField P b hN τ Y) i),
      particleField_ae P b hN τ X i, particleField_ae P b hN τ Y i,
      ae_all_iff.2 hsub_all] with ω w1 w2 w3 w4
    rw [w1, Pi.sub_apply, w2, w3]
    have hb := b.norm_sub_le τ (X i ω) (Y i ω)
      (empiricalW2 hN fun j ↦ X j ω) (empiricalW2 hN fun j ↦ Y j ω)
    have hemp : dist (empiricalW2 hN fun j ↦ X j ω) (empiricalW2 hN fun j ↦ Y j ω) ≤
        Real.sqrt ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖(X j - Y j) ω‖ ^ 2) := by
      have hsum_w : ∑ j : Fin N, ‖(X j - Y j) ω‖ ^ 2 = ∑ j : Fin N, ‖X j ω - Y j ω‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [w4 j]
      rw [hsum_w]
      exact Real.le_sqrt_of_sq_le (dist_empiricalW2_sq_le hN _ _)
    have hbd : ‖b.toFun τ (X i ω) (empiricalW2 hN fun j ↦ X j ω) -
          b.toFun τ (Y i ω) (empiricalW2 hN fun j ↦ Y j ω)‖ ≤ f₁ ω + f₂ ω := by
      refine hb.trans ?_
      rw [← w4 i]
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hemp) b.lip.2).trans_eq
        (by dsimp only [f₁, f₂]; rw [mul_add]; congr 1)
    exact hbd.trans (Real.le_norm_self _)
  have hel_mono : eLpNorm ((particleField P b hN τ X) i - (particleField P b hN τ Y) i :
        L2Variable Ω P E) 2 (P : Measure Ω) ≤
      eLpNorm f₁ 2 (P : Measure Ω) + eLpNorm f₂ 2 (P : Measure Ω) :=
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae_le).trans (eLpNorm_add_le one_le_two)
  have htoReal : ‖(particleField P b hN τ X) i - (particleField P b hN τ Y) i‖ ≤
      (eLpNorm f₁ 2 (P : Measure Ω)).toReal + (eLpNorm f₂ 2 (P : Measure Ω)).toReal := by
    rw [Lp.norm_def, ← ENNReal.toReal_add hf₁_mem.eLpNorm_lt_top.ne hf₂_mem.eLpNorm_lt_top.ne]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨hf₁_mem.eLpNorm_lt_top.ne, hf₂_mem.eLpNorm_lt_top.ne⟩) hel_mono
  have hf₁_norm : (eLpNorm f₁ 2 (P : Measure Ω)).toReal = (b.lip : ℝ) * ‖X i - Y i‖ := by
    have heq : f₁ = (b.lip : ℝ) • fun ω ↦ ‖(X i - Y i) ω‖ := rfl
    rw [heq, eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (NNReal.coe_nonneg b.lip),
      eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
  have hf₂_norm : (eLpNorm f₂ 2 (P : Measure Ω)).toReal ≤ (b.lip : ℝ) * ‖X - Y‖ / Real.sqrt N := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    have he2 := hf₂_mem.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat] at he2
    have hnn : 0 ≤ ∫ ω, ‖f₂ ω‖ ^ (2 : ℝ) ∂(P : Measure Ω) := integral_nonneg fun _ ↦ by positivity
    have hsq_eq : (eLpNorm f₂ 2 (P : Measure Ω)).toReal ^ 2 = ∫ ω, f₂ ω ^ 2 ∂(P : Measure Ω) := by
      rw [he2, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast,
        ← Real.rpow_mul hnn]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsq_eq, integral_congr_ae hf₂_ae_sq, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ hint_comp j]
    simp_rw [← l2_norm_sq_eq_integral]
    have hnorm_sum : ∑ j : Fin N, ‖X j - Y j‖ ^ 2 = ‖X - Y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; rfl
    rw [hnorm_sum, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    exact le_of_eq (by ring)
  exact htoReal.trans (add_le_add (le_of_eq hf₁_norm) hf₂_norm)

private theorem gronwall_linear_bound {T K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc 0 T)) (hu0 : u 0 ≤ 0)
    (hinc : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      u t - u s ≤ ∫ τ in s..t, (K * u τ + δ)) :
    ∀ t ∈ Icc 0 T, u t ≤ δ * t * Real.exp (K * t) := by
  have hgr := ODE.le_add_integral_exp_of_sub_le_integral_l1 hu_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) hinc
  intro t ht
  have hint2 : ∫ s in (0 : ℝ)..t, δ * Real.exp (∫ _ in s..t, K) ≤
      δ * t * Real.exp (K * t) := by
    have hc : Continuous fun s ↦ δ * Real.exp (∫ _ in s..t, K) := by
      refine continuous_const.mul (Real.continuous_exp.comp ?_)
      simp_rw [intervalIntegral.integral_const, smul_eq_mul]; fun_prop
    calc ∫ s in (0 : ℝ)..t, δ * Real.exp (∫ _ in s..t, K)
        ≤ ∫ _ in (0 : ℝ)..t, δ * Real.exp (K * t) :=
          intervalIntegral.integral_mono_on ht.1 (hc.intervalIntegrable (μ := volume) 0 t)
            (continuous_const.intervalIntegrable (μ := volume) 0 t) fun s hs ↦
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
                rw [intervalIntegral.integral_const, smul_eq_mul]
                nlinarith [hs.1, hK])) hδ
      _ = δ * t * Real.exp (K * t) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  have h0e : u 0 * Real.exp (∫ _ in (0 : ℝ)..t, K) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hu0 (Real.exp_pos _).le
  linarith [hgr t ht, hint2, h0e]

/-- **Quantitative `O(1/√N)` Sznitman propagation of chaos for nonlinear interactions (`20.02`,
`20.03`, `[sznitman1991]`).**
Given any Lipschitz feature map `Φ : E → K` into a separable real Hilbert space `K`, any
non-additive Lipschitz drift `b(t, x, μ) = F(t, x, ∫ Φ(y) dμ(y))` on an arbitrary separable real
Banach space `E`, an i.i.d. `N`-particle system `X` driven by independent copies `N_path` of a
continuous `L²` forcing `N₀`, and the McKean–Vlasov limit `Y₀` on `[0, T]` with
`sup_{[0,T]} ‖Y₀‖ ≤ M`:
1. the collective `L²` empirical error is `O(1)` (`O(1/√N)` RMS per particle), and
2. every single particle `X_t^i` converges in `L²` (and its marginal law `law (X_t^i)` converges
   in `W₂` to `law P₀ (Y₀ t)`) at the explicit rate `O(1/√N)`.
This differs from `[sznitman1991]` by covering non-additive compositions `F(t, x, ∫ Φ(y) dμ(y))`
with Banach state `E` and Hilbert feature space `K` under arbitrary continuous `L²` forcing. -/
@[main_result, cite sznitman1991 "Section I.1, Theorem 1.4 (Sznitman propagation of chaos)"
    (relation := adapted)]
theorem sznitman_propagation_of_chaos_rate
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [SecondCountableTopology K]
    (Φ : E → K) (LΦ : ℝ≥0) (hΦ : LipschitzWith LΦ Φ)
    (F : ℝ → E → K → E) (LF : ℝ≥0)
    (hF : ∀ t x x' z z', ‖F t x z - F t x' z'‖ ≤ LF * (‖x - x'‖ + ‖z - z'‖))
    (hFt : ∀ x z, Continuous fun t ↦ F t x z)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : ProbabilityMeasure Ω₀)
    (N₀ : ℝ → L2Variable Ω₀ P₀ E) (hN₀ : Continuous N₀) (ξ₀ : L2Variable Ω₀ P₀ E)
    {N : ℕ} (hN : 0 < N) {T M : ℝ} (hT : 0 ≤ T)
    (hM : ∀ s ∈ Icc 0 T, ‖solution P₀ (nonadditiveFeatureDrift (fun _ y ↦ Φ y) LΦ
      (fun _ _ y y' ↦ (hΦ.norm_sub_le y y').trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) LΦ.2))
      F LF hF hFt) N₀ hN₀ ξ₀ s‖ ≤ M) :
    let b := nonadditiveFeatureDrift (fun _ y ↦ Φ y) LΦ
      (fun _ _ y y' ↦ (hΦ.norm_sub_le y y').trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) LΦ.2)) F LF hF hFt
    let P := piProbabilityMeasure P₀ N
    let Y₀ := solution P₀ b N₀ hN₀ ξ₀
    let N_path := fun t ↦ iidParticleLift P₀ N (N₀ t)
    have hNp : Continuous N_path := (iidParticleLift P₀ N).continuous.comp hN₀
    let X := particleSolution P b hN N_path hNp (iidParticleLift P₀ N ξ₀)
    ∀ t ∈ Icc 0 T,
      ‖X t - iidParticleLift P₀ N (Y₀ t)‖ ≤
          (LF : ℝ) * (LΦ : ℝ) * M * t * Real.exp (2 * b.lip * t) ∧
        ∀ i : Fin N,
          dist (law P (X t i)) (law P₀ (Y₀ t)) ≤
              ‖X t i - coordPullback P₀ N i (Y₀ t)‖ ∧
            ‖X t i - coordPullback P₀ N i (Y₀ t)‖ ≤
              ((b.lip * T * Real.exp (2 * b.lip * T) + 1) *
                (LF : ℝ) * (LΦ : ℝ) * M * t * Real.exp (b.lip * t)) / Real.sqrt N := by
  intro b P Y₀ N_path hNp X
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  let Y : ℝ → L2ParticleSpace (Fin N → Ω₀) P E N := fun t ↦ iidParticleLift P₀ N (Y₀ t)
  have hY₀c : Continuous Y₀ := continuous_solution P₀ b N₀ hN₀ ξ₀
  have hYc : Continuous Y := (iidParticleLift P₀ N).continuous.comp hY₀c
  have hXc : Continuous X :=
    ((isLocallyCaratheodoryLipschitz_shiftedParticleField P b hN N_path hNp).continuous_evolution
      0 (iidParticleLift P₀ N ξ₀)).add hNp
  have hXeq : ∀ t, X t = iidParticleLift P₀ N ξ₀ +
      (∫ s in (0 : ℝ)..t, particleField P b hN s (X s)) + N_path t := fun t ↦ by
    have h := (isLocallyCaratheodoryLipschitz_shiftedParticleField P b hN N_path
      hNp).evolution_eq_add_intervalIntegral 0 t (iidParticleLift P₀ N ξ₀)
    simp only [X, particleSolution]
    rw [h]
    rfl
  have hYeq : ∀ t, Y t = iidParticleLift P₀ N ξ₀ +
      (∫ s in (0 : ℝ)..t, iidParticleLift P₀ N (b.lift P₀ s (Y₀ s))) + N_path t := fun t ↦ by
    have hb0 : Continuous fun s ↦ b.lift P₀ s (Y₀ s) := b.continuous_lift_comp P₀ hY₀c
    have hmap := congrArg (iidParticleLift P₀ N) (solution_eq P₀ b N₀ hN₀ ξ₀ t)
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (iidParticleLift P₀ N)
      (hb0.intervalIntegrable (μ := volume) 0 t)
    change _ = (iidParticleLift P₀ N) ((ξ₀ + ∫ s in (0 : ℝ)..t, b.lift P₀ s (Y₀ s)) + N₀ t)
      at hmap
    rw [map_add, map_add, ← hcomm] at hmap
    exact hmap
  let δ₀ : ℝ := (LF : ℝ) * (LΦ : ℝ) * M
  have hδ₀ : 0 ≤ δ₀ := by positivity
  have h_coll : ∀ t ∈ Icc 0 T, ‖X t - Y t‖ ≤ δ₀ * t * Real.exp (2 * b.lip * t) := by
    have hcont : ContinuousOn (fun t ↦ ‖X t - Y t‖) (Icc 0 T) :=
      (hXc.sub hYc).norm.continuousOn
    have hinc : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
        ‖X t - Y t‖ - ‖X s - Y s‖ ≤ ∫ τ in s..t, (2 * (b.lip : ℝ) * ‖X τ - Y τ‖ + δ₀) := by
      intro s hs t ht hst
      have hc1 : Continuous fun τ ↦ particleField P b hN τ (X τ) :=
        continuous_particleField_comp P b hN hXc
      have hc2 : Continuous fun τ ↦ iidParticleLift P₀ N (b.lift P₀ τ (Y₀ τ)) :=
        (iidParticleLift P₀ N).continuous.comp (b.continuous_lift_comp P₀ hY₀c)
      have hsub_eq : X t - Y t - (X s - Y s) =
          ∫ τ in s..t, (particleField P b hN τ (X τ) -
            iidParticleLift P₀ N (b.lift P₀ τ (Y₀ τ))) := by
        have hXst : X t - N_path t - (X s - N_path s) =
            ∫ τ in s..t, particleField P b hN τ (X τ) := by
          rw [hXeq t, hXeq s]
          have h := intervalIntegral.integral_add_adjacent_intervals
            (hc1.intervalIntegrable (μ := volume) 0 s) (hc1.intervalIntegrable (μ := volume) s t)
          have h' : (iidParticleLift P₀ N ξ₀ +
                ∫ r in (0 : ℝ)..t, particleField P b hN r (X r)) -
              (iidParticleLift P₀ N ξ₀ +
                ∫ r in (0 : ℝ)..s, particleField P b hN r (X r)) =
              ∫ r in s..t, particleField P b hN r (X r) := by
            rw [← h]; abel
          simpa [add_sub_cancel_right] using h'
        have hYst : Y t - N_path t - (Y s - N_path s) =
            ∫ τ in s..t, iidParticleLift P₀ N (b.lift P₀ τ (Y₀ τ)) := by
          rw [hYeq t, hYeq s]
          have h := intervalIntegral.integral_add_adjacent_intervals
            (hc2.intervalIntegrable (μ := volume) 0 s) (hc2.intervalIntegrable (μ := volume) s t)
          have h' : (iidParticleLift P₀ N ξ₀ +
                ∫ r in (0 : ℝ)..t, iidParticleLift P₀ N (b.lift P₀ r (Y₀ r))) -
              (iidParticleLift P₀ N ξ₀ +
                ∫ r in (0 : ℝ)..s, iidParticleLift P₀ N (b.lift P₀ r (Y₀ r))) =
              ∫ r in s..t, iidParticleLift P₀ N (b.lift P₀ r (Y₀ r)) := by
            rw [← h]; abel
          simpa [add_sub_cancel_right] using h'
        calc X t - Y t - (X s - Y s)
            = (X t - N_path t - (X s - N_path s)) - (Y t - N_path t - (Y s - N_path s)) := by abel
          _ = (∫ τ in s..t, particleField P b hN τ (X τ)) -
                ∫ τ in s..t, iidParticleLift P₀ N (b.lift P₀ τ (Y₀ τ)) := by rw [hXst, hYst]
          _ = ∫ τ in s..t, (particleField P b hN τ (X τ) -
                iidParticleLift P₀ N (b.lift P₀ τ (Y₀ τ))) :=
              (intervalIntegral.integral_sub (hc1.intervalIntegrable (μ := volume) s t)
                (hc2.intervalIntegrable (μ := volume) s t)).symm
      have hpw : ∀ τ ∈ Icc s t,
          ‖particleField P b hN τ (X τ) - iidParticleLift P₀ N (b.lift P₀ τ (Y₀ τ))‖ ≤
            2 * (b.lip : ℝ) * ‖X τ - Y τ‖ + δ₀ := by
        intro τ hτ
        have hτT : τ ∈ Icc 0 T := ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩
        have h1 := norm_particleField_sub_le P b hN τ (X τ) (Y τ)
        have h2 := (particle_vs_iid_drift_norm_le Φ LΦ hΦ F LF hF hFt P₀ hN τ (Y₀ τ)).2
        have h3 : (LF : ℝ) * (LΦ : ℝ) * ‖Y₀ τ‖ ≤ δ₀ :=
          mul_le_mul_of_nonneg_left (hM τ hτT) (by positivity)
        have htr := norm_sub_le_norm_sub_add_norm_sub
          (particleField P b hN τ (X τ)) (particleField P b hN τ (Y τ))
          (iidParticleLift P₀ N (b.lift P₀ τ (Y₀ τ)))
        linarith
      calc ‖X t - Y t‖ - ‖X s - Y s‖
          ≤ ‖X t - Y t - (X s - Y s)‖ := norm_sub_norm_le _ _
        _ = ‖∫ τ in s..t, (particleField P b hN τ (X τ) -
              iidParticleLift P₀ N (b.lift P₀ τ (Y₀ τ)))‖ := by rw [hsub_eq]
        _ ≤ ∫ τ in s..t, ‖particleField P b hN τ (X τ) -
              iidParticleLift P₀ N (b.lift P₀ τ (Y₀ τ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hst
        _ ≤ ∫ τ in s..t, (2 * (b.lip : ℝ) * ‖X τ - Y τ‖ + δ₀) :=
            intervalIntegral.integral_mono_on hst ((hc1.sub hc2).norm.intervalIntegrable
              (μ := volume) s t)
              ((((hXc.sub hYc).norm.const_mul _).add continuous_const).intervalIntegrable
                (μ := volume) s t) hpw
    have h0 : ‖X 0 - Y 0‖ ≤ 0 := by
      have h0eq : X 0 - Y 0 = 0 := by simp [hXeq 0, hYeq 0]
      simp [h0eq]
    exact gronwall_linear_bound (by positivity) hδ₀ hcont h0 hinc
  intro t ht
  refine ⟨h_coll t ht, fun i ↦ ?_⟩
  have hdist : dist (law P (X t i)) (law P₀ (Y₀ t)) ≤
      ‖X t i - coordPullback P₀ N i (Y₀ t)‖ := by
    rw [← law_coordPullback P₀ N i (Y₀ t)]
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      (lipschitz_law P (H := E)).dist_le_mul (X t i) (coordPullback P₀ N i (Y₀ t))
  refine ⟨hdist, ?_⟩
  let δ₁ : ℝ := ((b.lip * T * Real.exp (2 * b.lip * T) + 1) * δ₀) / Real.sqrt N
  have hδ₁ : 0 ≤ δ₁ := by positivity
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ L2Variable (Fin N → Ω₀) P E) i
  have hXc_i : Continuous fun s ↦ X s i := proj.continuous.comp hXc
  have hYc_i : Continuous fun s ↦ coordPullback P₀ N i (Y₀ s) :=
    (coordPullback P₀ N i).continuous.comp hY₀c
  have hcont_i : ContinuousOn (fun s ↦ ‖X s i - coordPullback P₀ N i (Y₀ s)‖) (Icc 0 T) :=
    (hXc_i.sub hYc_i).norm.continuousOn
  have hinc_i : ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, s ≤ u →
      ‖X u i - coordPullback P₀ N i (Y₀ u)‖ - ‖X s i - coordPullback P₀ N i (Y₀ s)‖ ≤
        ∫ τ in s..u, ((b.lip : ℝ) * ‖X τ i - coordPullback P₀ N i (Y₀ τ)‖ + δ₁) := by
    intro s hs u hu hsu
    have hc1 : Continuous fun τ ↦ (particleField P b hN τ (X τ)) i :=
      proj.continuous.comp (continuous_particleField_comp P b hN hXc)
    have hc2 : Continuous fun τ ↦ coordPullback P₀ N i (b.lift P₀ τ (Y₀ τ)) :=
      (coordPullback P₀ N i).continuous.comp (b.continuous_lift_comp P₀ hY₀c)
    have hX_proj : ∀ r, X r i = iidParticleLift P₀ N ξ₀ i +
        (∫ τ in (0 : ℝ)..r, (particleField P b hN τ (X τ)) i) + N_path r i := fun r ↦ by
      have h1 := ContinuousLinearMap.intervalIntegral_comp_comm proj
        ((continuous_particleField_comp P b hN hXc).intervalIntegrable (μ := volume) 0 r)
      have h2 := congrArg proj (hXeq r)
      rw [map_add, map_add, ← h1] at h2
      exact h2
    have hY_proj : ∀ r, coordPullback P₀ N i (Y₀ r) = iidParticleLift P₀ N ξ₀ i +
        (∫ τ in (0 : ℝ)..r, coordPullback P₀ N i (b.lift P₀ τ (Y₀ τ))) + N_path r i :=
      fun r ↦ by
        have h1 := (coordPullback P₀ N i).intervalIntegral_comp_comm
          ((b.continuous_lift_comp P₀ hY₀c).intervalIntegrable (μ := volume) 0 r)
        have h2 := congrArg (coordPullback P₀ N i) (solution_eq P₀ b N₀ hN₀ ξ₀ r)
        change (coordPullback P₀ N i) (Y₀ r) = (coordPullback P₀ N i)
          ((ξ₀ + ∫ τ in (0 : ℝ)..r, b.lift P₀ τ (Y₀ τ)) + N₀ r) at h2
        rw [map_add, map_add, ← h1] at h2
        exact h2
    have hsub_eq : X u i - coordPullback P₀ N i (Y₀ u) -
          (X s i - coordPullback P₀ N i (Y₀ s)) =
        ∫ τ in s..u, ((particleField P b hN τ (X τ)) i -
          coordPullback P₀ N i (b.lift P₀ τ (Y₀ τ))) := by
      have hXsu : X u i - N_path u i - (X s i - N_path s i) =
          ∫ τ in s..u, (particleField P b hN τ (X τ)) i := by
        rw [hX_proj u, hX_proj s]
        have h := intervalIntegral.integral_add_adjacent_intervals
          (hc1.intervalIntegrable (μ := volume) 0 s) (hc1.intervalIntegrable (μ := volume) s u)
        have h' : (iidParticleLift P₀ N ξ₀ i +
              ∫ τ in (0 : ℝ)..u, (particleField P b hN τ (X τ)) i) -
            (iidParticleLift P₀ N ξ₀ i +
              ∫ τ in (0 : ℝ)..s, (particleField P b hN τ (X τ)) i) =
            ∫ τ in s..u, (particleField P b hN τ (X τ)) i := by
          rw [← h]; abel
        simpa [add_sub_cancel_right] using h'
      have hYsu : coordPullback P₀ N i (Y₀ u) - N_path u i -
            (coordPullback P₀ N i (Y₀ s) - N_path s i) =
          ∫ τ in s..u, coordPullback P₀ N i (b.lift P₀ τ (Y₀ τ)) := by
        rw [hY_proj u, hY_proj s]
        have h := intervalIntegral.integral_add_adjacent_intervals
          (hc2.intervalIntegrable (μ := volume) 0 s) (hc2.intervalIntegrable (μ := volume) s u)
        have h' : (iidParticleLift P₀ N ξ₀ i +
              ∫ τ in (0 : ℝ)..u, coordPullback P₀ N i (b.lift P₀ τ (Y₀ τ))) -
            (iidParticleLift P₀ N ξ₀ i +
              ∫ τ in (0 : ℝ)..s, coordPullback P₀ N i (b.lift P₀ τ (Y₀ τ))) =
            ∫ τ in s..u, coordPullback P₀ N i (b.lift P₀ τ (Y₀ τ)) := by
          rw [← h]; abel
        simpa [add_sub_cancel_right] using h'
      calc X u i - coordPullback P₀ N i (Y₀ u) - (X s i - coordPullback P₀ N i (Y₀ s))
          = (X u i - N_path u i - (X s i - N_path s i)) -
              (coordPullback P₀ N i (Y₀ u) - N_path u i -
                (coordPullback P₀ N i (Y₀ s) - N_path s i)) := by abel
        _ = (∫ τ in s..u, (particleField P b hN τ (X τ)) i) -
              ∫ τ in s..u, coordPullback P₀ N i (b.lift P₀ τ (Y₀ τ)) := by rw [hXsu, hYsu]
        _ = ∫ τ in s..u, ((particleField P b hN τ (X τ)) i -
              coordPullback P₀ N i (b.lift P₀ τ (Y₀ τ))) :=
            (intervalIntegral.integral_sub (hc1.intervalIntegrable (μ := volume) s u)
              (hc2.intervalIntegrable (μ := volume) s u)).symm
    have hpw : ∀ τ ∈ Icc s u,
        ‖(particleField P b hN τ (X τ)) i - coordPullback P₀ N i (b.lift P₀ τ (Y₀ τ))‖ ≤
          (b.lip : ℝ) * ‖X τ i - coordPullback P₀ N i (Y₀ τ)‖ + δ₁ := by
      intro τ hτ
      have hτT : τ ∈ Icc 0 T := ⟨hs.1.trans hτ.1, hτ.2.trans hu.2⟩
      have h2 := (particle_vs_iid_drift_norm_le Φ LΦ hΦ F LF hF hFt P₀ hN τ (Y₀ τ)).1 i
      have h2' : ‖(particleField P b hN τ (Y τ)) i -
            coordPullback P₀ N i (b.lift P₀ τ (Y₀ τ))‖ ≤ δ₀ / Real.sqrt N :=
        h2.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hM τ hτT) (by positivity)) (Real.sqrt_nonneg N))
      have h1 : ‖(particleField P b hN τ (X τ)) i - (particleField P b hN τ (Y τ)) i‖ ≤
          (b.lip : ℝ) * ‖X τ i - coordPullback P₀ N i (Y₀ τ)‖ +
            (b.lip : ℝ) * ‖X τ - Y τ‖ / Real.sqrt N := by
        simpa [Y, iidParticleLift_apply] using
          norm_particleField_coord_sub_le P b hN τ (X τ) (Y τ) i
      have hcoll_τ : (b.lip : ℝ) * ‖X τ - Y τ‖ / Real.sqrt N ≤
          ((b.lip : ℝ) * T * Real.exp (2 * b.lip * T)) * δ₀ / Real.sqrt N := by
        have h1τ := h_coll τ hτT
        have hτle : τ ≤ T := hτT.2
        have hmono : Real.exp (2 * b.lip * τ) ≤ Real.exp (2 * b.lip * T) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hτle (by positivity))
        have hbd : ‖X τ - Y τ‖ ≤ δ₀ * T * Real.exp (2 * b.lip * T) :=
          h1τ.trans (mul_le_mul (mul_le_mul_of_nonneg_left hτle hδ₀) hmono
            (Real.exp_pos _).le (mul_nonneg hδ₀ hT))
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg N)
        calc (b.lip : ℝ) * ‖X τ - Y τ‖
            ≤ (b.lip : ℝ) * (δ₀ * T * Real.exp (2 * b.lip * T)) :=
              mul_le_mul_of_nonneg_left hbd b.lip.2
          _ = (b.lip : ℝ) * T * Real.exp (2 * b.lip * T) * δ₀ := by ring
      have htr := norm_sub_le_norm_sub_add_norm_sub
        ((particleField P b hN τ (X τ)) i) ((particleField P b hN τ (Y τ)) i)
        (coordPullback P₀ N i (b.lift P₀ τ (Y₀ τ)))
      have hδ₁_eq : (b.lip : ℝ) * T * Real.exp (2 * b.lip * T) * δ₀ / Real.sqrt N +
            δ₀ / Real.sqrt N = δ₁ := by
        dsimp only [δ₁]; ring
      linarith
    calc ‖X u i - coordPullback P₀ N i (Y₀ u)‖ - ‖X s i - coordPullback P₀ N i (Y₀ s)‖
        ≤ ‖X u i - coordPullback P₀ N i (Y₀ u) - (X s i - coordPullback P₀ N i (Y₀ s))‖ :=
          norm_sub_norm_le _ _
      _ = ‖∫ τ in s..u, ((particleField P b hN τ (X τ)) i -
            coordPullback P₀ N i (b.lift P₀ τ (Y₀ τ)))‖ := by rw [hsub_eq]
      _ ≤ ∫ τ in s..u, ‖(particleField P b hN τ (X τ)) i -
            coordPullback P₀ N i (b.lift P₀ τ (Y₀ τ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hsu
      _ ≤ ∫ τ in s..u, ((b.lip : ℝ) * ‖X τ i - coordPullback P₀ N i (Y₀ τ)‖ + δ₁) :=
          intervalIntegral.integral_mono_on hsu ((hc1.sub hc2).norm.intervalIntegrable
            (μ := volume) s u)
            ((((hXc_i.sub hYc_i).norm.const_mul _).add continuous_const).intervalIntegrable
              (μ := volume) s u) hpw
  have h0_i : ‖X 0 i - coordPullback P₀ N i (Y₀ 0)‖ ≤ 0 := by
    have h0eq : X 0 i - coordPullback P₀ N i (Y₀ 0) = 0 := by
      have hx0 := congrArg (fun Z : L2ParticleSpace (Fin N → Ω₀) P E N ↦ Z i) (hXeq 0)
      have hy0 := congrArg (coordPullback P₀ N i) (solution_eq P₀ b N₀ hN₀ ξ₀ 0)
      simp only [intervalIntegral.integral_same, add_zero] at hx0 hy0
      rw [hx0, hy0, map_add]
      simp [N_path, iidParticleLift_apply]
    simp [h0eq]
  refine (gronwall_linear_bound b.lip.2 hδ₁ hcont_i h0_i hinc_i t ht).trans_eq ?_
  dsimp only [δ₁, δ₀]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  ac_rfl

end PropagationOfChaos

end OptimizationDynamics.McKeanVlasovFlow
