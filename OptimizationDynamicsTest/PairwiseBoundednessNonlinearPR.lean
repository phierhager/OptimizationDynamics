/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.FrankWolfe.PairwiseAndFullyCorrective
import OptimizationDynamics.Convergence.StochasticOptimization.BoundednessExtensions
import OptimizationDynamics.Convergence.StochasticOptimization.NonlinearPolyakRuppert

/-!
# Regression tests for PFW/FCFW, boundedness extensions, and nonlinear Polyak–Ruppert

Concrete instantiations and `#print axioms` checks for roadmap entries `5.09`, `8.06`, and `8.07`.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace NNReal

namespace OptimizationDynamicsTest.PairwiseBoundednessNonlinearPR

open OptimizationDynamics OptimizationDynamics.StochasticOptimization

section FrankWolfe509

private def atoms1D : Fin 2 → ℝ
  | 0 => 0
  | 1 => 1

private noncomputable def grad1D (x : ℝ) : StrongDual ℝ ℝ :=
  x • ContinuousLinearMap.id ℝ ℝ

private lemma polytope_atoms1D : polytope atoms1D = Icc (0 : ℝ) 1 := by
  ext x; constructor
  · rintro ⟨α, hα0, hα1, rfl⟩
    simp only [Fin.sum_univ_two, atoms1D, smul_eq_mul, mul_zero, mul_one,
      zero_add] at *
    exact ⟨hα0 1, by linarith [hα0 0]⟩
  · rintro ⟨hx0, hx1⟩
    refine ⟨![1 - x, x], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> dsimp <;> linarith
    · simp
    · simp [atoms1D]

private lemma strongConvex_half_sq :
    StrongConvexOn (polytope atoms1D) 1 (fun x : ℝ ↦ x ^ 2 / 2) := by
  refine ⟨by rw [polytope_atoms1D]; exact convex_Icc 0 1, ?_⟩
  intro x _ y _ a b _ _ hab
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have h1 : a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2 =
      a * b / 2 * (x - y) ^ 2 := by
    calc a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2
        = a * (1 - a) / 2 * (x - y) ^ 2 := by rw [show b = 1 - a by linarith]; ring
      _ = a * b / 2 * (x - y) ^ 2 := by rw [show 1 - a = b by linarith]
  linarith [h1]

private lemma hasFDerivAt_half_sq (x : ℝ) :
    HasFDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (grad1D x) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
    simpa using (hasDerivAt_pow 2 x).div_const 2
  have hfd := hd.hasFDerivAt
  have heq : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) x = grad1D x := by
    ext; simp [grad1D]
  exact heq ▸ hfd

private lemma lip_grad1D : LipschitzOnWith 1 grad1D (polytope atoms1D) := by
  intro x _ y _
  simp only [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (by
    rw [show grad1D x - grad1D y = (x - y) • ContinuousLinearMap.id ℝ ℝ by
      ext; simp [grad1D],
      norm_smul, ContinuousLinearMap.norm_id, mul_one])

private lemma pw_atoms1D : ∀ α : Fin 2 → ℝ, (∀ i, 0 ≤ α i) → ∑ i, α i = 1 →
    baryEval atoms1D α ≠ 0 →
      (1 : ℝ) * grad1D (baryEval atoms1D α) (baryEval atoms1D α - 0) ≤
        ‖baryEval atoms1D α - 0‖ *
          grad1D (baryEval atoms1D α)
            (atoms1D (awayAtom atoms1D α (grad1D (baryEval atoms1D α))) -
              atoms1D (fwAtom atoms1D (grad1D (baryEval atoms1D α)))) := by
  intro α hα0 _ hne
  have hval : baryEval atoms1D α = α 1 := by
    simp [baryEval, Fin.sum_univ_two, atoms1D, smul_eq_mul]
  have hpos : 0 < α 1 := lt_of_le_of_ne (hα0 1) (by rw [hval] at hne; exact Ne.symm hne)
  have hfw : grad1D (α 1) (atoms1D (fwAtom atoms1D (grad1D (α 1)))) ≤
      grad1D (α 1) (atoms1D 0) :=
    ((Finset.exists_min_image Finset.univ
      (fun j ↦ grad1D (α 1) (atoms1D j)) Finset.univ_nonempty).choose_spec).2 0 (Finset.mem_univ 0)
  have hne_s : (activeSupport α).Nonempty := ⟨1, by simpa [activeSupport] using hpos⟩
  have haway_ge : grad1D (α 1) (atoms1D 1) ≤
      grad1D (α 1) (atoms1D (awayAtom atoms1D α (grad1D (α 1)))) := by
    dsimp [awayAtom]; rw [dite_eq_left hne_s]
    exact ((Finset.exists_max_image (activeSupport α)
      (fun j ↦ grad1D (α 1) (atoms1D j)) hne_s).choose_spec).2 1
      (by simpa [activeSupport] using hpos)
  rw [hval, sub_zero, map_sub, Real.norm_of_nonneg hpos.le]
  have hg1 : grad1D (α 1) (atoms1D 1) = α 1 := by simp [grad1D, atoms1D]
  have hg0 : grad1D (α 1) (atoms1D 0) = 0 := by simp [grad1D, atoms1D]
  have hga : grad1D (α 1) (α 1) = α 1 ^ 2 := by simp [grad1D]; ring
  nlinarith [hfw, haway_ge, hg1, hg0, hga, hpos]

example : Tendsto (fun n ↦ (pairwiseFW atoms1D 1 grad1D ![0, 1] n) ^ 2 / 2) atTop (𝓝 0) := by
  have h := pairwiseFW_linear_convergence atoms1D (L := 1) (by norm_num) (μ := 1) (by norm_num)
    strongConvex_half_sq (fun x _ ↦ hasFDerivAt_half_sq x) lip_grad1D
    (xStar := 0) (by rw [polytope_atoms1D]; exact ⟨le_rfl, zero_le_one⟩)
    (fun x _ ↦ by
      change (0 : ℝ) ^ 2 / 2 ≤ x ^ 2 / 2
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      positivity)
    (δ := 1) (by norm_num) pw_atoms1D
    (α₀ := ![0, 1]) (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two])
  simpa using h.2.2.2

example : ∃ α : ℕ → Fin 2 → ℝ, IsFCFWSeq atoms1D (fun x : ℝ ↦ x ^ 2 / 2) grad1D α ∧
    Tendsto (fun n ↦ (baryEval atoms1D (α n)) ^ 2 / 2) atTop (𝓝 0) := by
  obtain ⟨α, hseq, _⟩ := exists_fcfw_seq atoms1D (f := fun x : ℝ ↦ x ^ 2 / 2) (D := grad1D)
    (by fun_prop) (α₀ := ![0, 1]) (fun i ↦ by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_two])
  have h := fcfw_linear_convergence atoms1D (L := 1) (by norm_num) (μ := 1) (by norm_num)
    strongConvex_half_sq (fun x _ ↦ hasFDerivAt_half_sq x) lip_grad1D
    (xStar := 0) (by rw [polytope_atoms1D]; exact ⟨le_rfl, zero_le_one⟩)
    (fun x _ ↦ by
      change (0 : ℝ) ^ 2 / 2 ≤ x ^ 2 / 2
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      positivity)
    (δ := 1) (by norm_num) pw_atoms1D hseq
  exact ⟨α, hseq, by simpa using h.2.2.2⟩

end FrankWolfe509

section Boundedness806

private noncomputable abbrev μ0 : Measure Bool := Measure.dirac true
private abbrev ℱ0 : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
  { seq := fun _ ↦ ⊤
    mono' := fun _ _ _ ↦ le_rfl
    le' := fun _ ↦ le_rfl }
private def zeroSeq : ℕ → Bool → ℝ := fun _ _ ↦ 0

private lemma zeroSeq_condExp : ∀ k, μ0[zeroSeq k | ℱ0 k] =ᵐ[μ0] 0 := fun k ↦ by
  have h : zeroSeq k = fun _ ↦ (0 : ℝ) := rfl
  rw [h, condExp_const (ℱ0.le k) (0 : ℝ)]
  exact Filter.EventuallyEq.rfl

private lemma zeroSeq_var : ∀ k, μ0[fun ω ↦ ‖zeroSeq k ω‖ ^ 2 | ℱ0 k] ≤ᵐ[μ0] fun _ ↦ 0 := fun k ↦ by
  have h : (fun ω ↦ ‖zeroSeq k ω‖ ^ 2) = fun _ ↦ (0 : ℝ) := by ext; simp [zeroSeq]
  rw [h, condExp_const (ℱ0.le k) (0 : ℝ)]

example : ∀ᵐ ω ∂μ0, BddAbove (Set.range fun n : ℕ ↦ ‖zeroSeq n ω‖) := by
  have h := sgd_almost_sure_bounded_of_weighted_noise (E := ℝ) (Ω := Bool) (μ := μ0) (ℱ := ℱ0)
    (F := id) (xStar := 0) (μ_m := 1) (L := 1) (A := 0) (B := 0)
    (η := fun _ ↦ 1) (σ := fun _ ↦ 0) (x := zeroSeq) (ξ := zeroSeq)
    (fun v ↦ by simp [sq]) (fun v ↦ by simp)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (by simp) (fun _ ↦ stronglyMeasurable_const) (memLp_const 0)
    (fun _ _ ↦ by simp [zeroSeq]) (fun _ ↦ memLp_const 0) zeroSeq_condExp
    le_rfl le_rfl (fun k ↦ by simpa [zeroSeq] using zeroSeq_var k)
  filter_upwards [h] with ω hω
  exact hω.2

example : ∀ n : ℕ, ∫ ω, ‖zeroSeq n ω - 0‖ ^ 2 ∂μ0 ≤
    max (∫ ω, ‖zeroSeq 0 ω - 0‖ ^ 2 ∂μ0) (2 * 0 * (1 / 2) / 1) :=
  sgd_l2_bounded_of_bounded_steps (E := ℝ) (Ω := Bool) (μ := μ0) (ℱ := ℱ0)
    (F := id) (xStar := 0) (μ_m := 1) (L := 1) (A := 0) (B := 0) (c := 1 / 2)
    (η := fun _ ↦ 1 / 2) (x := zeroSeq) (ξ := zeroSeq)
    one_pos (fun v ↦ by simp [sq]) (fun v ↦ by simp)
    (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (by norm_num) (by norm_num)
    (fun _ ↦ stronglyMeasurable_const) (memLp_const 0)
    (fun _ _ ↦ by simp [zeroSeq]) (fun _ ↦ memLp_const 0) zeroSeq_condExp
    le_rfl le_rfl (fun k ↦ by simpa [zeroSeq] using zeroSeq_var k)

example : ∀ᵐ ω ∂μ0, BddAbove (Set.range fun n : ℕ ↦ ‖zeroSeq n ω‖) :=
  sgd_almost_sure_bounded_of_bounded_noise_non_l2 (E := ℝ) (Ω := Bool) (μ := μ0)
    (F := id) (xStar := 0) (μ_m := 1) (L := 1) (M_ξ := 0) (c := 1 / 2)
    (η := fun _ ↦ 1 / 2) (x := zeroSeq) (ξ := zeroSeq)
    one_pos (by norm_num) le_rfl (by norm_num)
    (fun v ↦ by simp [sq]) (fun v ↦ by simp)
    (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (by norm_num)
    (fun _ _ ↦ by simp [zeroSeq]) (fun _ ↦ ae_of_all _ fun _ ↦ by simp [zeroSeq])

example : ∀ᵐ ω ∂μ0, BddAbove (Set.range fun n : ℕ ↦ ‖zeroSeq n ω‖) := by
  have hmem : (0 : ℝ) ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have h := projectedSGD_almost_sure_bounded_of_monotone_drift
    (E := ℝ) (Ω := Bool) (μ := μ0) (ℱ := ℱ0)
    (C := Ici (0 : ℝ)) (hne := ⟨(0 : ℝ), hmem⟩) (hC := isClosed_Ici) (hconv := convex_Ici 0)
    (F := id) (xStar := 0) (hxStar := hmem)
    (L := 1) (A := 0) (B := 0)
    (η := fun _ ↦ 0) (x := zeroSeq) (ξ := zeroSeq)
    (fun v ↦ by simp [sq_nonneg]) (fun v ↦ by simp) continuous_id
    (fun _ ↦ le_rfl) (by simp)
    (fun _ ↦ stronglyMeasurable_const) (memLp_const 0)
    (fun _ _ ↦ by
      have hP := isMetricProjection_metricProjection
        (⟨(0 : ℝ), hmem⟩ : (Ici (0 : ℝ)).Nonempty)
        isClosed_Ici.isComplete (convex_Ici 0)
      change (0 : ℝ) = metricProjection (Ici 0) (0 - 0 • (id 0 + 0))
      rw [zero_smul, sub_zero]
      exact (hP.apply_of_mem hmem).symm)
    (fun _ ↦ memLp_const 0) zeroSeq_condExp
    le_rfl le_rfl (fun k ↦ by simpa [zeroSeq] using zeroSeq_var k)
  filter_upwards [h] with ω hω
  exact hω.2

example (u v : ℝ) : ‖u + v‖ ^ (3 / 2 : ℝ) ≤
    ‖u‖ ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * ‖u‖ ^ ((3 / 2 : ℝ) - 2) * ⟪u, v⟫_ℝ + 9 * ‖v‖ ^ (3 / 2 : ℝ) :=
  hilbert_norm_add_rpow_le (by norm_num) (by norm_num) u v

example : ∀ᵐ ω ∂μ0, BddAbove (Set.range fun n : ℕ ↦ ‖zeroSeq n ω‖) := by
  have h := sgd_almost_sure_bounded_of_lp_noise (E := ℝ) (Ω := Bool) (μ := μ0) (ℱ := ℱ0)
    (p := 3 / 2) (by norm_num) (by norm_num)
    (F := id) (xStar := 0) (L := 1) (A := 0) (B := 0)
    (η := fun _ ↦ 0) (x := zeroSeq) (ξ := zeroSeq)
    (fun v ↦ by simp [sq_nonneg]) (fun v ↦ by simp) (by norm_num) continuous_id
    (fun _ ↦ le_rfl) (by simp)
    (fun _ ↦ stronglyMeasurable_const) (memLp_const 0)
    (fun _ _ ↦ by simp [zeroSeq]) (fun _ ↦ memLp_const 0) zeroSeq_condExp
    le_rfl le_rfl (fun k ↦ by
      have hv : (fun ω ↦ ‖zeroSeq k ω‖ ^ (3 / 2 : ℝ)) = fun _ ↦ (0 : ℝ) := by ext; simp [zeroSeq]
      rw [hv, condExp_const (ℱ0.le k) (0 : ℝ)]
      exact Filter.Eventually.of_forall fun _ ↦ by simp [zeroSeq])
  filter_upwards [h] with ω hω
  exact hω.2

end Boundedness806

section NonlinearPR807

example : ∃ K ≥ 0, ∀ n : ℕ, 1 ≤ n →
    ∫ ω, ‖((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
      robbinsMonro (id : ℝ → ℝ) (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ (3 / 4 : ℝ))
        zeroSeq (fun _ ↦ (0 : ℝ)) k ω) - 0‖ ^ 2 ∂μ0 ≤ K / (n : ℝ) :=
  polyak_ruppert_nonlinear_hilbert_mse_le (E := ℝ) (Ω := Bool) (μ := μ0) (ℱ := ℱ0)
    (A := ContinuousLinearEquiv.refl ℝ ℝ) (F := id) (xStar := 0)
    (κ := 1) (L := 1) (M := 0) (C := 0) (c_η := 1) (γ := 1) (α := 3 / 4)
    one_pos (by norm_num) le_rfl le_rfl one_pos le_rfl (by norm_num) (by norm_num)
    (fun v ↦ by simp [sq]) (fun v ↦ by simp) (fun v ↦ by simp) continuous_id
    (ξ := zeroSeq) (fun _ ↦ stronglyMeasurable_const) zeroSeq_condExp
    (fun _ ↦ ae_of_all _ fun _ ↦ by simp [zeroSeq]) 0

example : Tendsto (fun n : ℕ ↦ (n : ℝ) *
    ∫ ω, ⟪(1 : ℝ), ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
      robbinsMonro (id : ℝ → ℝ) (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ (3 / 4 : ℝ))
        zeroSeq (fun _ ↦ (0 : ℝ)) k ω) - 0⟫_ℝ ^ 2 ∂μ0) atTop (𝓝 0) :=
  polyak_ruppert_nonlinear_covariance_optimality (E := ℝ) (Ω := Bool) (μ := μ0) (ℱ := ℱ0)
    (A := ContinuousLinearEquiv.refl ℝ ℝ) (F := id) (xStar := 0) (u := 1)
    (κ := 1) (L := 1) (M := 0) (C := 0) (c_η := 1) (γ := 1) (α := 3 / 4) (σ_w2 := 0)
    one_pos (by norm_num) le_rfl le_rfl one_pos le_rfl (by norm_num) (by norm_num)
    (fun v ↦ by simp [sq]) (fun v ↦ by simp) (fun v ↦ by simp) continuous_id
    (ξ := zeroSeq) (fun _ ↦ stronglyMeasurable_const) zeroSeq_condExp
    (fun _ ↦ ae_of_all _ fun _ ↦ by simp [zeroSeq])
    (by
      dsimp only
      have heq : (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          ∫ ω, ⟪ContinuousLinearMap.adjoint
            (ContinuousLinearEquiv.refl ℝ ℝ).symm.toContinuousLinearMap 1,
            zeroSeq k ω⟫_ℝ ^ 2 ∂μ0) = fun _ ↦ (0 : ℝ) := by
        ext n; simp [zeroSeq]
      rw [heq]; exact tendsto_const_nhds) 0

example (u : ℝ) : 0 ≤ ⟪u, ((ContinuousLinearMap.id ℝ ℝ - ContinuousLinearMap.id ℝ ℝ).comp
    ((ContinuousLinearMap.id ℝ ℝ).comp
      (ContinuousLinearMap.adjoint
        (ContinuousLinearMap.id ℝ ℝ - ContinuousLinearMap.id ℝ ℝ)))) u⟫_ℝ :=
  (polyak_ruppert_covariance_loewner_minimal (E := ℝ)
    (ContinuousLinearEquiv.refl ℝ ℝ)
    (ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.id ℝ ℝ)
    (fun x ↦ by simp [sq_nonneg])
    (by
      have hid : (ContinuousLinearMap.id ℝ ℝ).comp
          (ContinuousLinearEquiv.refl ℝ ℝ).toContinuousLinearMap = ContinuousLinearMap.id ℝ ℝ := by
        ext; rfl
      rw [hid, ContinuousLinearMap.adjoint_id]
      ext
      simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      have h : (ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ ℝ -
          (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)) 1 = 1 / 2 := by
        rw [map_sub, map_smul, ContinuousLinearMap.adjoint_id]
        norm_num
      rw [h]; norm_num)).2 u

end NonlinearPR807

end OptimizationDynamicsTest.PairwiseBoundednessNonlinearPR

open OptimizationDynamics OptimizationDynamics.StochasticOptimization in
#print axioms pairwiseFW_linear_convergence
open OptimizationDynamics OptimizationDynamics.StochasticOptimization in
#print axioms fcfw_linear_convergence
open OptimizationDynamics OptimizationDynamics.StochasticOptimization in
#print axioms sgd_almost_sure_bounded_of_weighted_noise
open OptimizationDynamics OptimizationDynamics.StochasticOptimization in
#print axioms sgd_l2_bounded_of_bounded_steps
open OptimizationDynamics OptimizationDynamics.StochasticOptimization in
#print axioms sgd_almost_sure_bounded_of_bounded_noise_non_l2
open OptimizationDynamics OptimizationDynamics.StochasticOptimization in
#print axioms projectedSGD_almost_sure_bounded_of_monotone_drift
open OptimizationDynamics OptimizationDynamics.StochasticOptimization in
#print axioms sgd_almost_sure_bounded_of_lp_noise
open OptimizationDynamics OptimizationDynamics.StochasticOptimization in
#print axioms polyak_ruppert_nonlinear_hilbert_mse_le
open OptimizationDynamics OptimizationDynamics.StochasticOptimization in
#print axioms polyak_ruppert_nonlinear_covariance_optimality
open OptimizationDynamics OptimizationDynamics.StochasticOptimization in
#print axioms polyak_ruppert_nonlinear_hilbert_directional_clt
open OptimizationDynamics OptimizationDynamics.StochasticOptimization in
#print axioms polyak_ruppert_covariance_loewner_minimal
