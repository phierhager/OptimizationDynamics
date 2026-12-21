/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.StrongMarkov
public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Probability.FiniteInvariant
import OptimizationDynamics.Convergence.MarkovChain.Mixing
import OptimizationDynamics.Probability.PoissonMartingale

/-!
# Markovian stochastic approximation (`8.03`)

Finite-time convergence bounds for stochastic approximation iterates driven by a Markov chain
`ω : ℕ → S` under `markovTrajectoryMeasure K μ`:

1. **Poisson-equation constant-step bound (`markovian_sa_poisson_const_step_mean_square_le`)**:
   Under strong coercivity of the stationary drift `F`, linear growth of `g`, and a bounded,
   Lipschitz-in-state Poisson solution `b v s - ∫ y, b v y ∂K s = g v s - F v`, the Markovian
   perturbation decomposes via telescoping Poisson potentials, slowly-varying iterate drift
   `O(η₀)`, and a zero-expectation `Filtration.piLE`-martingale difference, yielding geometric
   decay to an `O(η₀)` neighborhood (`[srikant2019]`).
2. **Poisson-equation diminishing-step bound (`markovian_sa_poisson_diminishing_mean_square_le`)**:
   With `η n = 2 / (κ * (n + γ))`, weighted telescoping on the Poisson-shifted Lyapunov sequence
   produces an explicit `O(1 / (n + γ))` finite-time mean-square bound (`[srikant2019]`).
3. **Finite-state Doeblin mixing bound (`markovian_sa_finite_doeblin_const_step_mean_square_le`)**:
   For finite Markov chains satisfying uniform Doeblin minorization `δ * ν t ≤ (K s).real {t}`,
   `τ`-step conditioning via `markovChain_l1_error_le` bounds the Markovian bias by a lag error
   `O(τ η₀)` plus the geometric mixing error `(1 - δ)^τ` (`[srikant2019]`).
-/

@[expose] public section

set_option linter.style.longFile 1900

open Finset Filter MeasureTheory ProbabilityTheory Preorder Set
open scoped InnerProductSpace NNReal Topology

namespace OptimizationDynamics.StochasticOptimization

section Recursion

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Markovian stochastic approximation recursion driven by a trajectory `ω : ℕ → S`:
`x (n + 1) ω = x n ω - η n • g (x n ω) (ω n)`. -/
def markovianSA (g : E → S → E) (η : ℕ → ℝ) (x₀ : E) : ℕ → (ℕ → S) → E
  | 0, _ => x₀
  | n + 1, ω => markovianSA g η x₀ n ω - η n • g (markovianSA g η x₀ n ω) (ω n)

@[simp, nolint provenance taxonomy]
theorem markovianSA_zero (g : E → S → E) (η : ℕ → ℝ) (x₀ : E) (ω : ℕ → S) :
    markovianSA g η x₀ 0 ω = x₀ := rfl

@[simp, nolint provenance taxonomy]
theorem markovianSA_succ (g : E → S → E) (η : ℕ → ℝ) (x₀ : E) (n : ℕ) (ω : ℕ → S) :
    markovianSA g η x₀ (n + 1) ω =
      markovianSA g η x₀ n ω - η n • g (markovianSA g η x₀ n ω) (ω n) := rfl

end Recursion

section Helpers

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace S]

private lemma measurable_inner {α : Type*} [MeasurableSpace α] {f g : α → E}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ ⟪f a, g a⟫_ℝ) :=
  continuous_inner.measurable.comp (hf.prodMk hg)

private def markovianSAHist (g : E → S → E) (η : ℕ → ℝ) (x₀ : E) :
    (n : ℕ) → (Finset.Iic n → S) → E
  | 0, _ => x₀
  | n + 1, h =>
    let prev : Finset.Iic n → S := fun i ↦ h ⟨i.1, Finset.mem_Iic.mpr
      ((Finset.mem_Iic.mp i.2).trans (Nat.le_succ n))⟩
    markovianSAHist g η x₀ n prev - η n • g (markovianSAHist g η x₀ n prev)
      (h ⟨n, Finset.mem_Iic.mpr (Nat.le_succ n)⟩)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace S] in
private lemma markovianSA_eq_hist (g : E → S → E) (η : ℕ → ℝ) (x₀ : E) (n : ℕ) (ω : ℕ → S) :
    markovianSA g η x₀ n ω = markovianSAHist g η x₀ n (frestrictLe n ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [markovianSA_succ, markovianSAHist, frestrictLe_apply]
    rw [ih]
    rfl

private lemma markovianSAHist_measurable {g : E → S → E}
    (hg : Measurable (Function.uncurry g)) (η : ℕ → ℝ) (x₀ : E) (n : ℕ) :
    Measurable (markovianSAHist g η x₀ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hprev : Measurable (fun h : Finset.Iic (n + 1) → S ↦
        (fun i : Finset.Iic n ↦ h ⟨i.1, Finset.mem_Iic.mpr
          ((Finset.mem_Iic.mp i.2).trans (Nat.le_succ n))⟩)) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hxn : Measurable (fun h : Finset.Iic (n + 1) → S ↦
        markovianSAHist g η x₀ n (fun i ↦ h ⟨i.1, Finset.mem_Iic.mpr
          ((Finset.mem_Iic.mp i.2).trans (Nat.le_succ n))⟩)) := ih.comp hprev
    have hsn : Measurable (fun h : Finset.Iic (n + 1) → S ↦
        h ⟨n, Finset.mem_Iic.mpr (Nat.le_succ n)⟩) := measurable_pi_apply _
    exact hxn.sub ((hg.comp (hxn.prodMk hsn)).const_smul (η n))

private lemma markovianSA_measurable {g : E → S → E}
    (hg : Measurable (Function.uncurry g)) (η : ℕ → ℝ) (x₀ : E) (n : ℕ) :
    Measurable (markovianSA g η x₀ n) := by
  have heq : markovianSA g η x₀ n = fun ω ↦ markovianSAHist g η x₀ n (frestrictLe n ω) := by
    ext ω; exact markovianSA_eq_hist g η x₀ n ω
  rw [heq]
  exact (markovianSAHist_measurable hg η x₀ n).comp (measurable_frestrictLe n)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace S] in
private lemma markovianSA_uniform_dist_bound {g : E → S → E} {xStar : E} {L_g σ_g : ℝ}
    (hL_g : 0 ≤ L_g) (hσ_g : 0 ≤ σ_g)
    (hg_bound : ∀ v s, ‖g v s‖ ≤ L_g * ‖v - xStar‖ + σ_g)
    {η : ℕ → ℝ} (hη : ∀ n, 0 ≤ η n) (x₀ : E) (n : ℕ) :
    ∃ C_n : ℝ, 0 ≤ C_n ∧ ∀ ω, ‖markovianSA g η x₀ n ω - xStar‖ ≤ C_n := by
  induction n with
  | zero => exact ⟨‖x₀ - xStar‖, norm_nonneg _, fun _ ↦ le_rfl⟩
  | succ n ih =>
    obtain ⟨C_n, _, hC⟩ := ih
    have hηn := hη n
    refine ⟨(1 + η n * L_g) * C_n + η n * σ_g, by positivity, fun ω ↦ ?_⟩
    rw [markovianSA_succ, sub_right_comm]
    calc ‖(markovianSA g η x₀ n ω - xStar) - η n • g (markovianSA g η x₀ n ω) (ω n)‖
        ≤ ‖markovianSA g η x₀ n ω - xStar‖ + ‖η n • g (markovianSA g η x₀ n ω) (ω n)‖ :=
          norm_sub_le _ _
      _ = ‖markovianSA g η x₀ n ω - xStar‖ + η n * ‖g (markovianSA g η x₀ n ω) (ω n)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hηn]
      _ ≤ ‖markovianSA g η x₀ n ω - xStar‖ +
            η n * (L_g * ‖markovianSA g η x₀ n ω - xStar‖ + σ_g) := by
          gcongr; exact hg_bound _ _
      _ = (1 + η n * L_g) * ‖markovianSA g η x₀ n ω - xStar‖ + η n * σ_g := by ring
      _ ≤ (1 + η n * L_g) * C_n + η n * σ_g := by gcongr; exact hC ω

private lemma markovianSA_integrable_dist_sq (K : Kernel S S) [IsMarkovKernel K]
    (μ : Measure S) [IsProbabilityMeasure μ] {g : E → S → E}
    (hg : Measurable (Function.uncurry g)) {xStar : E} {L_g σ_g : ℝ}
    (hL_g : 0 ≤ L_g) (hσ_g : 0 ≤ σ_g)
    (hg_bound : ∀ v s, ‖g v s‖ ≤ L_g * ‖v - xStar‖ + σ_g)
    {η : ℕ → ℝ} (hη : ∀ n, 0 ≤ η n) (x₀ : E) (n : ℕ) :
    Integrable (fun ω ↦ ‖markovianSA g η x₀ n ω - xStar‖ ^ 2) (markovTrajectoryMeasure K μ) := by
  obtain ⟨C_n, _, hC⟩ := markovianSA_uniform_dist_bound hL_g hσ_g hg_bound hη x₀ n
  refine Integrable.of_bound
    ((((markovianSA_measurable hg η x₀ n).sub measurable_const).norm.pow_const
      2).aestronglyMeasurable) (C_n ^ 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2

private lemma integral_markovTrajectory_succ_pair [StandardBorelSpace S] [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K] (μ : Measure S) [IsProbabilityMeasure μ]
    {g : E → S → E} (hg_m : Measurable (Function.uncurry g))
    (η : ℕ → ℝ) (x₀ : E) (n : ℕ)
    {ϕ : E → S → ℝ} (hϕ_m : Measurable (Function.uncurry ϕ))
    {M : ℝ} (hϕ_bound : ∀ ω y, |ϕ (markovianSA g η x₀ n ω) y| ≤ M) :
    (∫ ω, ϕ (markovianSA g η x₀ n ω) (ω (n + 1)) ∂markovTrajectoryMeasure K μ) =
      ∫ ω, (∫ y, ϕ (markovianSA g η x₀ n ω) y ∂K (ω n)) ∂markovTrajectoryMeasure K μ := by
  let ν : Measure (ℕ → S) := markovTrajectoryMeasure K μ
  let frestr : (ℕ → S) → (Finset.Iic n → S) := frestrictLe (π := fun _ : ℕ ↦ S) n
  let u : (Finset.Iic n → S) → E := markovianSAHist g η x₀ n
  let Fp : (Finset.Iic n → S) × S → ℝ := fun z ↦ ϕ (u z.1) z.2
  have hu_m : Measurable u := markovianSAHist_measurable hg_m η x₀ n
  have hFp_m : Measurable Fp := hϕ_m.comp ((hu_m.comp measurable_fst).prodMk measurable_snd)
  have hcomp : ⇑(condDistrib (fun x : ℕ → S ↦ x (n + 1)) frestr ν)
      =ᵐ[Measure.map frestr ν] ⇑(markovHistoryKernel K n) :=
    Kernel.condDistrib_trajMeasure (X := fun _ : ℕ ↦ S) (μ₀ := μ)
      (κ := markovHistoryKernel K) (a := n)
  have hpair_law : Measure.map (fun ω : ℕ → S ↦ (frestr ω, ω (n + 1))) ν =
      (Measure.map frestr ν).compProd (markovHistoryKernel K n) :=
    (condDistrib_ae_eq_iff_measure_eq_compProd
      (X := frestr) (Y := fun ω : ℕ → S ↦ ω (n + 1)) (μ := ν)
      (measurable_frestrictLe n).aemeasurable
      (measurable_pi_apply (n + 1)).aemeasurable
      (markovHistoryKernel K n)).mp hcomp
  have hbound_Fp : ∀ (ω : ℕ → S), |Fp (frestr ω, ω (n + 1))| ≤ M := by
    intro ω
    change |ϕ (markovianSAHist g η x₀ n (frestr ω)) (ω (n + 1))| ≤ M
    rw [← markovianSA_eq_hist]
    exact hϕ_bound ω (ω (n + 1))
  have hint_comp : Integrable Fp ((Measure.map frestr ν).compProd
      (markovHistoryKernel K n)) := by
    rw [← hpair_law]
    refine (integrable_map_measure hFp_m.aestronglyMeasurable
      ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))).aemeasurable).mpr ?_
    exact Integrable.of_bound (hFp_m.comp ((measurable_frestrictLe n).prodMk
      (measurable_pi_apply (n + 1)))).aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hbound_Fp ω))
  have h1 : (∫ ω, ϕ (markovianSA g η x₀ n ω) (ω (n + 1)) ∂ν) =
      ∫ z, Fp z ∂Measure.map (fun ω : ℕ → S ↦ (frestr ω, ω (n + 1))) ν := by
    rw [integral_map ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))).aemeasurable
      hFp_m.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp [Fp, u, frestr]
    rw [markovianSA_eq_hist]
  have h2 : ∫ z, Fp z ∂((Measure.map frestr ν).compProd (markovHistoryKernel K n)) =
      ∫ h, (∫ y, Fp (h, y) ∂markovHistoryKernel K n h) ∂Measure.map frestr ν :=
    Measure.integral_compProd hint_comp
  have hK_sm : StronglyMeasurable
      (fun h : Finset.Iic n → S ↦ ∫ y, Fp (h, y) ∂markovHistoryKernel K n h) :=
    (hFp_m.stronglyMeasurable).integral_kernel_prod_right
  have h3 : (∫ h, (∫ y, Fp (h, y) ∂markovHistoryKernel K n h) ∂Measure.map frestr ν) =
      ∫ ω, (∫ y, ϕ (markovianSA g η x₀ n ω) y ∂K (ω n)) ∂ν := by
    rw [integral_map (measurable_frestrictLe n).aemeasurable hK_sm.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    change (∫ y, ϕ (u (frestr ω)) y ∂K ((frestr ω) ⟨n, mem_Iic.mpr le_rfl⟩)) =
      ∫ y, ϕ (markovianSA g η x₀ n ω) y ∂K (ω n)
    rw [show u (frestr ω) = markovianSA g η x₀ n ω from (markovianSA_eq_hist g η x₀ n ω).symm]
    rfl
  rw [h1, hpair_law, h2, h3]

private lemma real_inner_integral_eq [CompleteSpace E] {μK : Measure S} [IsProbabilityMeasure μK]
    (u : E) {f : S → E} (hf_m : Measurable f) {M : ℝ} (hf_b : ∀ y, ‖f y‖ ≤ M) :
    (∫ y, ⟪u, f y⟫_ℝ ∂μK) = ⟪u, ∫ y, f y ∂μK⟫_ℝ := by
  have hi : Integrable f μK :=
    Integrable.of_bound hf_m.aestronglyMeasurable M (ae_of_all _ hf_b)
  simpa only [innerSL_apply_apply] using (innerSL ℝ u).integral_comp_comm hi

private lemma young_div8 {κ η a b : ℝ} (hκ : 0 < κ) (hη : 0 < η) :
    2 * η ^ 2 * a * b ≤ κ * η / 8 * b ^ 2 + 8 * η ^ 3 * a ^ 2 / κ := by
  have hsq : 0 ≤ (κ * η * b - 8 * η ^ 2 * a) ^ 2 := sq_nonneg _
  have hpos : 0 < 8 * κ * η := by positivity
  have hk0 : κ ≠ 0 := hκ.ne'
  have h1 : 8 * κ * η * (κ * η / 8 * b ^ 2) = (κ * η * b) ^ 2 := by ring
  have h2 : 8 * κ * η * (8 * η ^ 3 * a ^ 2 / κ) = (8 * η ^ 2 * a) ^ 2 := by field_simp
  have h3 : 8 * κ * η * (2 * η ^ 2 * a * b) = 2 * (κ * η * b) * (8 * η ^ 2 * a) := by ring
  have h4 : (κ * η * b - 8 * η ^ 2 * a) ^ 2 =
      (κ * η * b) ^ 2 - 2 * (κ * η * b) * (8 * η ^ 2 * a) + (8 * η ^ 2 * a) ^ 2 := by ring
  have hmul : 8 * κ * η * (2 * η ^ 2 * a * b) ≤
      8 * κ * η * (κ * η / 8 * b ^ 2 + 8 * η ^ 3 * a ^ 2 / κ) := by
    rw [mul_add]
    linarith
  exact le_of_mul_le_mul_left hmul hpos

private lemma poisson_one_step_scalar
    {κ η η' L_g σ_g M_b L_b dk_norm step_norm dkp_norm Φk Φkp
      F_inner b_diff_inner d_diff_inner : ℝ}
    (hκ : 0 < κ) (hη : 0 < η) (hM_b : 0 ≤ M_b)
    (_hdk_nn : 0 ≤ dk_norm) (hdkp_nn : 0 ≤ dkp_norm)
    (hs1 : 4 * η * (L_g ^ 2 + L_b * L_g) ≤ κ)
    (hdiff1 : 0 ≤ η - η') (hdiff2 : η - η' ≤ κ * η ^ 2 / 2)
    (hF : κ * dk_norm ^ 2 ≤ F_inner)
    (hstep_sq : step_norm ^ 2 ≤ 2 * η ^ 2 * L_g ^ 2 * dk_norm ^ 2 + 2 * η ^ 2 * σ_g ^ 2)
    (hdkp_norm : dkp_norm ≤ 2 * dk_norm + η * σ_g)
    (hΦk_b : -Φk ≤ M_b * dk_norm)
    (hΦkp_b : Φkp ≤ M_b * dkp_norm)
    (hb_diff : -(2 * η * b_diff_inner) ≤
      2 * η ^ 2 * L_b * L_g * dk_norm ^ 2 + 2 * η ^ 2 * (L_b * σ_g) * dk_norm)
    (hd_diff : -(2 * η * d_diff_inner) ≤
      2 * η ^ 2 * (M_b * L_g) * dk_norm + 2 * η ^ 2 * M_b * σ_g) :
    (κ * η * dk_norm ^ 2 - 2 * η * F_inner) + step_norm ^ 2 - 2 * κ * η ^ 2 * Φk -
      2 * η * b_diff_inner - 2 * η * d_diff_inner + 2 * (η - η') * Φkp ≤
      2 * η ^ 2 * (σ_g ^ 2 + M_b * σ_g) +
        η ^ 3 * (16 * κ * M_b ^ 2 + κ * M_b * σ_g +
          8 * (L_b ^ 2 * σ_g ^ 2 + M_b ^ 2 * L_g ^ 2) / κ) := by
  have hyoung1 : 2 * κ * η ^ 2 * M_b * dk_norm ≤
      κ * η / 8 * dk_norm ^ 2 + 8 * κ * η ^ 3 * M_b ^ 2 := by
    have hsq : 0 ≤ (κ * η * dk_norm - 8 * κ * η ^ 2 * M_b) ^ 2 := sq_nonneg _
    have hpos : 0 < 8 * κ * η := by positivity
    nlinarith
  have hyoung2 : 2 * η ^ 2 * (L_b * σ_g) * dk_norm ≤
      κ * η / 8 * dk_norm ^ 2 + 8 * η ^ 3 * (L_b * σ_g) ^ 2 / κ := young_div8 hκ hη
  have hyoung3 : 2 * η ^ 2 * (M_b * L_g) * dk_norm ≤
      κ * η / 8 * dk_norm ^ 2 + 8 * η ^ 3 * (M_b * L_g) ^ 2 / κ := young_div8 hκ hη
  have hdiff_term : 2 * (η - η') * Φkp ≤
      κ * η / 8 * dk_norm ^ 2 + 8 * κ * η ^ 3 * M_b ^ 2 + κ * η ^ 3 * M_b * σ_g := by
    have h1 : 2 * (η - η') * Φkp ≤ 2 * (η - η') * (M_b * dkp_norm) :=
      mul_le_mul_of_nonneg_left hΦkp_b (by linarith)
    have h2 : 2 * (η - η') * (M_b * dkp_norm) ≤
        2 * (κ * η ^ 2 / 2) * (M_b * (2 * dk_norm + η * σ_g)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hdkp_norm hM_b)
        (mul_nonneg hM_b hdkp_nn) (by positivity)
    have h3 : 2 * (κ * η ^ 2 / 2) * (M_b * (2 * dk_norm + η * σ_g)) =
        2 * κ * η ^ 2 * M_b * dk_norm + κ * η ^ 3 * M_b * σ_g := by ring
    linarith [h1.trans (h2.trans_eq h3), hyoung1]
  have hΦk_term : -(2 * κ * η ^ 2 * Φk) ≤
      κ * η / 8 * dk_norm ^ 2 + 8 * κ * η ^ 3 * M_b ^ 2 := by
    have h1 : -(2 * κ * η ^ 2 * Φk) ≤ 2 * κ * η ^ 2 * (M_b * dk_norm) :=
      (show -(2 * κ * η ^ 2 * Φk) = 2 * κ * η ^ 2 * (-Φk) by ring).le.trans
        (mul_le_mul_of_nonneg_left hΦk_b (by positivity))
    linarith [h1, hyoung1]
  have hquad_cancel : 4 * η ^ 2 * L_g ^ 2 + 4 * η ^ 2 * L_b * L_g ≤ κ * η := by
    have := mul_le_mul_of_nonneg_right hs1 hη.le
    linarith
  have hdk_coef : (2 * η ^ 2 * L_g ^ 2 + 2 * η ^ 2 * L_b * L_g +
      κ * η / 8 + κ * η / 8 + κ * η / 8 + κ * η / 8 - κ * η) * dk_norm ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hF_term : κ * η * dk_norm ^ 2 - 2 * η * F_inner ≤ -(κ * η * dk_norm ^ 2) := by
    nlinarith [hη.le, hF]
  have hy23 : 2 * η ^ 2 * (L_b * σ_g) * dk_norm + 2 * η ^ 2 * (M_b * L_g) * dk_norm ≤
      κ * η / 8 * dk_norm ^ 2 + κ * η / 8 * dk_norm ^ 2 +
      8 * η ^ 3 * (L_b ^ 2 * σ_g ^ 2 + M_b ^ 2 * L_g ^ 2) / κ := by
    have hsum := add_le_add hyoung2 hyoung3
    have hdiv : 8 * η ^ 3 * (L_b * σ_g) ^ 2 / κ + 8 * η ^ 3 * (M_b * L_g) ^ 2 / κ =
        8 * η ^ 3 * (L_b ^ 2 * σ_g ^ 2 + M_b ^ 2 * L_g ^ 2) / κ := by ring
    linarith
  have hsum_all :=
    add_le_add (add_le_add (add_le_add hF_term hstep_sq) (add_le_add hΦk_term hb_diff))
      (add_le_add hd_diff hdiff_term)
  have heq1 : -(κ * η * dk_norm ^ 2) + (2 * η ^ 2 * L_g ^ 2 * dk_norm ^ 2 + 2 * η ^ 2 * σ_g ^ 2) +
      (κ * η / 8 * dk_norm ^ 2 + 8 * κ * η ^ 3 * M_b ^ 2) +
      (2 * η ^ 2 * L_b * L_g * dk_norm ^ 2 + 2 * η ^ 2 * (L_b * σ_g) * dk_norm) +
      ((2 * η ^ 2 * (M_b * L_g) * dk_norm + 2 * η ^ 2 * M_b * σ_g) +
        (κ * η / 8 * dk_norm ^ 2 + 8 * κ * η ^ 3 * M_b ^ 2 + κ * η ^ 3 * M_b * σ_g)) =
      (2 * η ^ 2 * L_g ^ 2 + 2 * η ^ 2 * L_b * L_g + κ * η / 8 + κ * η / 8 + κ * η / 8 +
        κ * η / 8 - κ * η) * dk_norm ^ 2 -
        (κ * η / 8 * dk_norm ^ 2 + κ * η / 8 * dk_norm ^ 2) +
        (2 * η ^ 2 * (L_b * σ_g) * dk_norm + 2 * η ^ 2 * (M_b * L_g) * dk_norm) +
        (2 * η ^ 2 * (σ_g ^ 2 + M_b * σ_g) + 16 * κ * η ^ 3 * M_b ^ 2 + κ * η ^ 3 * M_b * σ_g) := by
    ring
  have heq2 : η ^ 3 * (16 * κ * M_b ^ 2 + κ * M_b * σ_g +
      8 * (L_b ^ 2 * σ_g ^ 2 + M_b ^ 2 * L_g ^ 2) / κ) =
      16 * κ * η ^ 3 * M_b ^ 2 + κ * η ^ 3 * M_b * σ_g +
        8 * η ^ 3 * (L_b ^ 2 * σ_g ^ 2 + M_b ^ 2 * L_g ^ 2) / κ := by
    ring
  linarith

private lemma markovianSA_poisson_one_step [CompleteSpace E]
    [StandardBorelSpace S] [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K] (μ : Measure S) [IsProbabilityMeasure μ]
    {g : E → S → E} {F : E → E} {b : E → S → E} {xStar : E}
    {κ L_g σ_g M_b L_b : ℝ}
    (hκ : 0 < κ) (hL_g : 0 ≤ L_g) (hσ_g : 0 ≤ σ_g) (hM_b : 0 ≤ M_b) (hL_b : 0 ≤ L_b)
    (hg_m : Measurable (Function.uncurry g)) (hb_m : Measurable (Function.uncurry b))
    (hmono : ∀ v, κ * ‖v - xStar‖ ^ 2 ≤ ⟪F v, v - xStar⟫_ℝ)
    (hg_bound : ∀ v s, ‖g v s‖ ≤ L_g * ‖v - xStar‖ + σ_g)
    (hpoisson : ∀ v s, b v s - (∫ y, b v y ∂K s) = g v s - F v)
    (hb_bound : ∀ v s, ‖b v s‖ ≤ M_b)
    (hb_lip : ∀ u v s, ‖b u s - b v s‖ ≤ L_b * ‖u - v‖)
    {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (x₀ : E) (k : ℕ)
    (hstep1 : 4 * η k * (L_g ^ 2 + L_b * L_g) ≤ κ)
    (hstep3 : η k * L_g ≤ 1)
    (hdiff : 0 ≤ η k - η (k + 1) ∧ η k - η (k + 1) ≤ κ * η k ^ 2 / 2) :
    let ν := markovTrajectoryMeasure K μ
    let x := markovianSA g η x₀
    let Φ := fun j (ω : ℕ → S) ↦ ⟪x j ω - xStar, b (x j ω) (ω j)⟫_ℝ
    let V := fun j ↦ ∫ ω, (‖x j ω - xStar‖ ^ 2 - 2 * η j * Φ j ω) ∂ν
    V (k + 1) ≤ (1 - κ * η k) * V k +
      (2 * η k ^ 2 * (σ_g ^ 2 + M_b * σ_g) +
        η k ^ 3 * (16 * κ * M_b ^ 2 + κ * M_b * σ_g +
          8 * (L_b ^ 2 * σ_g ^ 2 + M_b ^ 2 * L_g ^ 2) / κ)) := by
  let ν := markovTrajectoryMeasure K μ
  let x := markovianSA g η x₀
  let Φ : ℕ → (ℕ → S) → ℝ := fun j ω ↦ ⟪x j ω - xStar, b (x j ω) (ω j)⟫_ℝ
  have hη_nn : ∀ j, 0 ≤ η j := fun j ↦ (hη j).le
  have hxm (j : ℕ) : Measurable (x j) := markovianSA_measurable hg_m η x₀ j
  have hbm (j1 j2 : ℕ) : Measurable (fun ω ↦ b (x j1 ω) (ω j2)) :=
    hb_m.comp ((hxm j1).prodMk (measurable_pi_apply j2))
  have hΦ_int (j : ℕ) : Integrable (Φ j) ν := by
    obtain ⟨C_j, _, hC_j⟩ := markovianSA_uniform_dist_bound hL_g hσ_g hg_bound hη_nn x₀ j
    refine Integrable.of_bound
      (measurable_inner ((hxm j).sub measurable_const) (hbm j j)).aestronglyMeasurable
      (C_j * M_b) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hC_j ω) (hb_bound _ _)
      (norm_nonneg _) (le_trans (norm_nonneg _) (hC_j ω)))
  have hdist_int (j : ℕ) : Integrable (fun ω ↦ ‖x j ω - xStar‖ ^ 2) ν :=
    markovianSA_integrable_dist_sq K μ hg_m hL_g hσ_g hg_bound hη_nn x₀ j
  obtain ⟨C_k, _, hC_k⟩ := markovianSA_uniform_dist_bound hL_g hσ_g hg_bound hη_nn x₀ k
  let ϕ : E → S → ℝ := fun v s ↦ ⟪v - xStar, b v s⟫_ℝ
  have hϕ_m : Measurable (Function.uncurry ϕ) :=
    measurable_inner (measurable_fst.sub measurable_const) hb_m
  have hϕ_b : ∀ ω y, |ϕ (x k ω) y| ≤ C_k * M_b := fun ω y ↦
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hC_k ω) (hb_bound _ _)
      (norm_nonneg _) (le_trans (norm_nonneg _) (hC_k ω)))
  have hpair := integral_markovTrajectory_succ_pair K μ hg_m η x₀ k hϕ_m hϕ_b
  have hint_succ : Integrable (fun ω ↦ ϕ (x k ω) (ω (k + 1))) ν :=
    Integrable.of_bound
      (measurable_inner ((hxm k).sub measurable_const) (hbm k (k + 1))).aestronglyMeasurable
      (C_k * M_b) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hϕ_b ω (ω (k + 1)))
  have hK_sm : StronglyMeasurable (fun ω ↦ ∫ y, ϕ (x k ω) y ∂K (ω k)) := by
    have hK0 : StronglyMeasurable (fun z : E × S ↦ ∫ y, ϕ z.1 y ∂K z.2) := by
      let ψ : (E × S) → S → ℝ := fun z y ↦ ϕ z.1 y
      have hψ_m : StronglyMeasurable (Function.uncurry ψ) :=
        (hϕ_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
      exact hψ_m.integral_kernel_prod_right (κ := K.comap Prod.snd measurable_snd)
    exact hK0.comp_measurable ((hxm k).prodMk (measurable_pi_apply k))
  have hint_K : Integrable (fun ω ↦ ∫ y, ϕ (x k ω) y ∂K (ω k)) ν :=
    Integrable.of_bound hK_sm.aestronglyMeasurable (C_k * M_b) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one,
        mul_one] using
        norm_integral_le_of_norm_le_const (μ := K (ω k))
          (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hϕ_b ω y)))
  have hmart_zero :
      (∫ ω, (ϕ (x k ω) (ω (k + 1)) - ∫ y, ϕ (x k ω) y ∂K (ω k)) ∂ν) = 0 := by
    rw [integral_sub hint_succ hint_K, hpair, sub_self]
  let err (ω : ℕ → S) : ℝ :=
    -(2 * η k * (ϕ (x k ω) (ω (k + 1)) - ∫ y, ϕ (x k ω) y ∂K (ω k)))
  have herr_int : Integrable err ν := ((hint_succ.sub hint_K).const_mul (2 * η k)).neg
  have herr_zero : ∫ ω, err ω ∂ν = 0 := by
    dsimp [err]
    rw [integral_neg, integral_const_mul, hmart_zero, mul_zero, neg_zero]
  let rhs_pt (ω : ℕ → S) : ℝ :=
    (1 - κ * η k) * (‖x k ω - xStar‖ ^ 2 - 2 * η k * Φ k ω) +
      (2 * η k ^ 2 * (σ_g ^ 2 + M_b * σ_g) +
        η k ^ 3 * (16 * κ * M_b ^ 2 + κ * M_b * σ_g +
          8 * (L_b ^ 2 * σ_g ^ 2 + M_b ^ 2 * L_g ^ 2) / κ)) + err ω
  have hpt : ∀ ω, ‖x (k + 1) ω - xStar‖ ^ 2 - 2 * η (k + 1) * Φ (k + 1) ω ≤ rhs_pt ω := by
    intro ω
    have hηk : 0 < η k := hη k
    let dk := x k ω - xStar
    let dkp := x (k + 1) ω - xStar
    let step := η k • g (x k ω) (ω k)
    have hstep_eq : dkp = dk - step := by
      change markovianSA g η x₀ (k + 1) ω - xStar = (markovianSA g η x₀ k ω - xStar) - step
      rw [markovianSA_succ, sub_right_comm]
    have hdiff_x : x (k + 1) ω - x k ω = -step := by
      change markovianSA g η x₀ (k + 1) ω - markovianSA g η x₀ k ω = -step
      rw [markovianSA_succ]; abel
    have hstep_norm : ‖step‖ ≤ η k * (L_g * ‖dk‖ + σ_g) := by
      dsimp [step]
      rw [norm_smul, Real.norm_of_nonneg (hη k).le]
      exact mul_le_mul_of_nonneg_left (hg_bound _ _) (hη k).le
    have hdkp_norm : ‖dkp‖ ≤ 2 * ‖dk‖ + η k * σ_g := by
      calc ‖dkp‖ = ‖dk - step‖ := by rw [hstep_eq]
        _ ≤ ‖dk‖ + ‖step‖ := norm_sub_le _ _
        _ ≤ ‖dk‖ + η k * (L_g * ‖dk‖ + σ_g) := by gcongr
        _ = (1 + η k * L_g) * ‖dk‖ + η k * σ_g := by ring
        _ ≤ (1 + 1) * ‖dk‖ + η k * σ_g := by gcongr
        _ = 2 * ‖dk‖ + η k * σ_g := by ring
    have hnorm_exp : ‖dkp‖ ^ 2 = ‖dk‖ ^ 2 - 2 * η k * ⟪g (x k ω) (ω k), dk⟫_ℝ + ‖step‖ ^ 2 := by
      rw [hstep_eq, norm_sub_sq_real]
      dsimp [step]
      rw [real_inner_smul_right, real_inner_comm]
      ring
    have hpois : g (x k ω) (ω k) = F (x k ω) + (b (x k ω) (ω k) - ∫ y, b (x k ω) y ∂K (ω k)) :=
      eq_add_of_sub_eq' (hpoisson (x k ω) (ω k)).symm
    have hinner_split : ⟪g (x k ω) (ω k), dk⟫_ℝ =
        ⟪F (x k ω), dk⟫_ℝ + (Φ k ω - ∫ y, ϕ (x k ω) y ∂K (ω k)) := by
      rw [hpois, inner_add_left, inner_sub_left, real_inner_comm dk (b (x k ω) (ω k)),
        real_inner_comm dk (∫ y, b (x k ω) y ∂K (ω k))]
      have hm_b : Measurable (fun y ↦ b (x k ω) y) :=
        hb_m.comp (measurable_const.prodMk measurable_id)
      rw [← real_inner_integral_eq dk hm_b (hb_bound (x k ω))]
    have herr1 : |⟪dk, b (x k ω) (ω (k + 1)) - b (x (k + 1) ω) (ω (k + 1))⟫_ℝ| ≤
        L_b * ‖dk‖ * ‖step‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have hlip := hb_lip (x k ω) (x (k + 1) ω) (ω (k + 1))
      rw [show x k ω - x (k + 1) ω = step by rw [← neg_sub, hdiff_x, neg_neg]] at hlip
      have h2 := mul_le_mul_of_nonneg_left hlip (norm_nonneg dk)
      linarith [show ‖dk‖ * (L_b * ‖step‖) = L_b * ‖dk‖ * ‖step‖ by ring]
    have herr2 : |⟪dk - dkp, b (x (k + 1) ω) (ω (k + 1))⟫_ℝ| ≤ M_b * ‖step‖ := by
      have hdsub : dk - dkp = step := by rw [hstep_eq]; abel
      rw [hdsub]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have h2 := mul_le_mul_of_nonneg_left (hb_bound (x (k + 1) ω) (ω (k + 1))) (norm_nonneg step)
      linarith [show ‖step‖ * M_b = M_b * ‖step‖ by ring]
    have hΦk_b : |Φ k ω| ≤ M_b * ‖dk‖ := by
      dsimp [Φ, dk]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have h2 := mul_le_mul_of_nonneg_left (hb_bound (x k ω) (ω k)) (norm_nonneg dk)
      linarith [show ‖dk‖ * M_b = M_b * ‖dk‖ by ring]
    have hΦkp_b : |Φ (k + 1) ω| ≤ M_b * ‖dkp‖ := by
      dsimp [Φ, dkp]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have h2 := mul_le_mul_of_nonneg_left (hb_bound (x (k + 1) ω) (ω (k + 1))) (norm_nonneg dkp)
      linarith [show ‖dkp‖ * M_b = M_b * ‖dkp‖ by ring]
    have htel : Φ k ω - ∫ y, ϕ (x k ω) y ∂K (ω k) =
        Φ k ω - Φ (k + 1) ω +
          (ϕ (x k ω) (ω (k + 1)) - ∫ y, ϕ (x k ω) y ∂K (ω k)) +
          ⟪dk, b (x (k + 1) ω) (ω (k + 1)) - b (x k ω) (ω (k + 1))⟫_ℝ +
          ⟪dkp - dk, b (x (k + 1) ω) (ω (k + 1))⟫_ℝ := by
      have ha : ⟪dk, b (x (k + 1) ω) (ω (k + 1)) - b (x k ω) (ω (k + 1))⟫_ℝ =
          ⟪dk, b (x (k + 1) ω) (ω (k + 1))⟫_ℝ - ϕ (x k ω) (ω (k + 1)) :=
        inner_sub_right _ _ _
      have hb : ⟪dkp - dk, b (x (k + 1) ω) (ω (k + 1))⟫_ℝ =
          Φ (k + 1) ω - ⟪dk, b (x (k + 1) ω) (ω (k + 1))⟫_ℝ :=
        inner_sub_left _ _ _
      linarith
    have hstep_sq : ‖step‖ ^ 2 ≤ 2 * η k ^ 2 * L_g ^ 2 * ‖dk‖ ^ 2 + 2 * η k ^ 2 * σ_g ^ 2 := by
      calc ‖step‖ ^ 2 ≤ (η k * (L_g * ‖dk‖ + σ_g)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hstep_norm 2
        _ = η k ^ 2 * (L_g * ‖dk‖ + σ_g) ^ 2 := by ring
        _ ≤ η k ^ 2 * (2 * (L_g * ‖dk‖) ^ 2 + 2 * σ_g ^ 2) := by
            gcongr; nlinarith [sq_nonneg (L_g * ‖dk‖ - σ_g)]
        _ = 2 * η k ^ 2 * L_g ^ 2 * ‖dk‖ ^ 2 + 2 * η k ^ 2 * σ_g ^ 2 := by ring
    have herr1' : -(2 * η k * ⟪dk, b (x (k + 1) ω) (ω (k + 1)) - b (x k ω) (ω (k + 1))⟫_ℝ) ≤
        2 * η k ^ 2 * L_b * L_g * ‖dk‖ ^ 2 + 2 * η k ^ 2 * (L_b * σ_g) * ‖dk‖ := by
      have hswap : -⟪dk, b (x (k + 1) ω) (ω (k + 1)) - b (x k ω) (ω (k + 1))⟫_ℝ =
          ⟪dk, b (x k ω) (ω (k + 1)) - b (x (k + 1) ω) (ω (k + 1))⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      rw [show -(2 * η k * ⟪dk, b (x (k + 1) ω) (ω (k + 1)) - b (x k ω) (ω (k + 1))⟫_ℝ) =
          2 * η k * (-⟪dk, b (x (k + 1) ω) (ω (k + 1)) - b (x k ω) (ω (k + 1))⟫_ℝ) by ring, hswap]
      have h1 : 2 * η k * ⟪dk, b (x k ω) (ω (k + 1)) - b (x (k + 1) ω) (ω (k + 1))⟫_ℝ ≤
          2 * η k * |⟪dk, b (x k ω) (ω (k + 1)) - b (x (k + 1) ω) (ω (k + 1))⟫_ℝ| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      have h2 : 2 * η k * (L_b * ‖dk‖ * ‖step‖) ≤
          2 * η k * (L_b * ‖dk‖ * (η k * (L_g * ‖dk‖ + σ_g))) := by
        gcongr
      calc 2 * η k * ⟪dk, b (x k ω) (ω (k + 1)) - b (x (k + 1) ω) (ω (k + 1))⟫_ℝ
          ≤ 2 * η k * (L_b * ‖dk‖ * ‖step‖) :=
            h1.trans (mul_le_mul_of_nonneg_left herr1 (by positivity))
        _ ≤ 2 * η k * (L_b * ‖dk‖ * (η k * (L_g * ‖dk‖ + σ_g))) := h2
        _ = 2 * η k ^ 2 * L_b * L_g * ‖dk‖ ^ 2 + 2 * η k ^ 2 * (L_b * σ_g) * ‖dk‖ := by ring
    have herr2' : -(2 * η k * ⟪dkp - dk, b (x (k + 1) ω) (ω (k + 1))⟫_ℝ) ≤
        2 * η k ^ 2 * (M_b * L_g) * ‖dk‖ + 2 * η k ^ 2 * M_b * σ_g := by
      have heq : -⟪dkp - dk, b (x (k + 1) ω) (ω (k + 1))⟫_ℝ =
          ⟪dk - dkp, b (x (k + 1) ω) (ω (k + 1))⟫_ℝ := by
        rw [← inner_neg_left, neg_sub]
      rw [show -(2 * η k * ⟪dkp - dk, b (x (k + 1) ω) (ω (k + 1))⟫_ℝ) =
          2 * η k * (-⟪dkp - dk, b (x (k + 1) ω) (ω (k + 1))⟫_ℝ) by ring, heq]
      have h1 : 2 * η k * ⟪dk - dkp, b (x (k + 1) ω) (ω (k + 1))⟫_ℝ ≤
          2 * η k * |⟪dk - dkp, b (x (k + 1) ω) (ω (k + 1))⟫_ℝ| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      have h2 : 2 * η k * (M_b * ‖step‖) ≤ 2 * η k * (M_b * (η k * (L_g * ‖dk‖ + σ_g))) := by
        gcongr
      calc 2 * η k * ⟪dk - dkp, b (x (k + 1) ω) (ω (k + 1))⟫_ℝ
          ≤ 2 * η k * (M_b * ‖step‖) :=
            h1.trans (mul_le_mul_of_nonneg_left herr2 (by positivity))
        _ ≤ 2 * η k * (M_b * (η k * (L_g * ‖dk‖ + σ_g))) := h2
        _ = 2 * η k ^ 2 * (M_b * L_g) * ‖dk‖ + 2 * η k ^ 2 * M_b * σ_g := by ring
    have hexpand : ‖dkp‖ ^ 2 - 2 * η (k + 1) * Φ (k + 1) ω =
        (1 - κ * η k) * (‖dk‖ ^ 2 - 2 * η k * Φ k ω) +
          ((κ * η k * ‖dk‖ ^ 2 - 2 * η k * ⟪F (x k ω), dk⟫_ℝ) +
            ‖step‖ ^ 2 - 2 * κ * η k ^ 2 * Φ k ω -
            2 * η k * ⟪dk, b (x (k + 1) ω) (ω (k + 1)) - b (x k ω) (ω (k + 1))⟫_ℝ -
            2 * η k * ⟪dkp - dk, b (x (k + 1) ω) (ω (k + 1))⟫_ℝ +
            2 * (η k - η (k + 1)) * Φ (k + 1) ω) + err ω := by
      rw [hnorm_exp, hinner_split, htel]
      dsimp [err]
      ring
    have hsum_main := poisson_one_step_scalar hκ hηk hM_b (norm_nonneg dk) (norm_nonneg dkp)
      hstep1 hdiff.1 hdiff.2 (hmono (x k ω)) hstep_sq hdkp_norm
      ((neg_le_abs _).trans hΦk_b) ((le_abs_self _).trans hΦkp_b) herr1' herr2'
    rw [hexpand]
    dsimp [rhs_pt]
    linarith [hsum_main]
  have hrhs_int : Integrable rhs_pt ν :=
    ((((hdist_int k).sub ((hΦ_int k).const_mul (2 * η k))).const_mul (1 - κ * η k)).add
      (integrable_const _)).add herr_int
  have hlhs_int : Integrable (fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2 - 2 * η (k + 1) * Φ (k + 1) ω) ν :=
    (hdist_int (k + 1)).sub ((hΦ_int (k + 1)).const_mul (2 * η (k + 1)))
  have hint_mono := integral_mono hlhs_int hrhs_int hpt
  have hrhs_eq : ∫ ω, rhs_pt ω ∂ν =
      (1 - κ * η k) * (∫ ω, (‖x k ω - xStar‖ ^ 2 - 2 * η k * Φ k ω) ∂ν) +
        (2 * η k ^ 2 * (σ_g ^ 2 + M_b * σ_g) +
          η k ^ 3 * (16 * κ * M_b ^ 2 + κ * M_b * σ_g +
            8 * (L_b ^ 2 * σ_g ^ 2 + M_b ^ 2 * L_g ^ 2) / κ)) := by
    let C_rhs : ℝ := 2 * η k ^ 2 * (σ_g ^ 2 + M_b * σ_g) +
      η k ^ 3 * (16 * κ * M_b ^ 2 + κ * M_b * σ_g +
        8 * (L_b ^ 2 * σ_g ^ 2 + M_b ^ 2 * L_g ^ 2) / κ)
    have hint_v : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2 - 2 * η k * Φ k ω) ν :=
      (hdist_int k).sub ((hΦ_int k).const_mul (2 * η k))
    have hint_sc : Integrable (fun ω ↦ (1 - κ * η k) * (‖x k ω - xStar‖ ^ 2 - 2 * η k * Φ k ω)) ν :=
      hint_v.const_mul (1 - κ * η k)
    have hint_base : Integrable
        (fun ω ↦ (1 - κ * η k) * (‖x k ω - xStar‖ ^ 2 - 2 * η k * Φ k ω) + C_rhs) ν :=
      hint_sc.add (integrable_const C_rhs)
    change ∫ ω, ((1 - κ * η k) * (‖x k ω - xStar‖ ^ 2 - 2 * η k * Φ k ω) + C_rhs + err ω) ∂ν = _
    rw [integral_add hint_base herr_int, herr_zero, add_zero,
      integral_add hint_sc (integrable_const C_rhs),
      integral_const_mul, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, one_mul]
  exact hint_mono.trans_eq hrhs_eq

private lemma markovianSA_poisson_V_bounds
    (K : Kernel S S) [IsMarkovKernel K] (μ : Measure S) [IsProbabilityMeasure μ]
    {g : E → S → E} {b : E → S → E} {xStar : E} {L_g σ_g M_b : ℝ}
    (hL_g : 0 ≤ L_g) (hσ_g : 0 ≤ σ_g) (_hM_b : 0 ≤ M_b)
    (hg_m : Measurable (Function.uncurry g)) (hb_m : Measurable (Function.uncurry b))
    (hg_bound : ∀ v s, ‖g v s‖ ≤ L_g * ‖v - xStar‖ + σ_g)
    (hb_bound : ∀ v s, ‖b v s‖ ≤ M_b)
    {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k) (x₀ : E) (n : ℕ) :
    let ν := markovTrajectoryMeasure K μ
    let x := markovianSA g η x₀
    let Φ := fun j (ω : ℕ → S) ↦ ⟪x j ω - xStar, b (x j ω) (ω j)⟫_ℝ
    let V := fun j ↦ ∫ ω, (‖x j ω - xStar‖ ^ 2 - 2 * η j * Φ j ω) ∂ν
    V 0 ≤ ‖x₀ - xStar‖ ^ 2 + 2 * η 0 * ‖x₀ - xStar‖ * M_b ∧
      (1 / 2 : ℝ) * (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂ν) - 2 * η n ^ 2 * M_b ^ 2 ≤ V n := by
  let ν := markovTrajectoryMeasure K μ
  let x := markovianSA g η x₀
  let Φ : ℕ → (ℕ → S) → ℝ := fun j ω ↦ ⟪x j ω - xStar, b (x j ω) (ω j)⟫_ℝ
  have hxm (j : ℕ) : Measurable (x j) := markovianSA_measurable hg_m η x₀ j
  have hbm (j : ℕ) : Measurable (fun ω ↦ b (x j ω) (ω j)) :=
    hb_m.comp ((hxm j).prodMk (measurable_pi_apply j))
  have hdist_int (j : ℕ) : Integrable (fun ω ↦ ‖x j ω - xStar‖ ^ 2) ν :=
    markovianSA_integrable_dist_sq K μ hg_m hL_g hσ_g hg_bound hη x₀ j
  have hΦ_int (j : ℕ) : Integrable (Φ j) ν := by
    obtain ⟨C_j, _, hC_j⟩ := markovianSA_uniform_dist_bound hL_g hσ_g hg_bound hη x₀ j
    refine Integrable.of_bound
      (measurable_inner ((hxm j).sub measurable_const) (hbm j)).aestronglyMeasurable
      (C_j * M_b) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hC_j ω) (hb_bound _ _)
      (norm_nonneg _) (le_trans (norm_nonneg _) (hC_j ω)))
  refine ⟨?_, ?_⟩
  · have hpt0 : ∀ ω, ‖x 0 ω - xStar‖ ^ 2 - 2 * η 0 * Φ 0 ω ≤
        ‖x₀ - xStar‖ ^ 2 + 2 * η 0 * ‖x₀ - xStar‖ * M_b := by
      intro ω
      have h0 : x 0 ω = x₀ := rfl
      have hΦ0 : |Φ 0 ω| ≤ ‖x₀ - xStar‖ * M_b := by
        dsimp [Φ]; rw [h0]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hb_bound _ _) (norm_nonneg _))
      have ha := neg_le_abs (Φ 0 ω)
      rw [h0]
      nlinarith [hη 0]
    exact (integral_mono ((hdist_int 0).sub ((hΦ_int 0).const_mul (2 * η 0)))
      (integrable_const _) hpt0).trans_eq (by
        rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
          one_mul])
  · have hptn : ∀ ω, (1 / 2 : ℝ) * ‖x n ω - xStar‖ ^ 2 - 2 * η n ^ 2 * M_b ^ 2 ≤
        ‖x n ω - xStar‖ ^ 2 - 2 * η n * Φ n ω := by
      intro ω
      have hΦn : |Φ n ω| ≤ ‖x n ω - xStar‖ * M_b := by
        dsimp [Φ]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hb_bound _ _) (norm_nonneg _))
      have hsq : 0 ≤ (‖x n ω - xStar‖ - 2 * η n * M_b) ^ 2 := sq_nonneg _
      have ha := le_abs_self (Φ n ω)
      nlinarith [hη n]
    have hl := integral_mono (((hdist_int n).const_mul (1 / 2 : ℝ)).sub (integrable_const _))
      ((hdist_int n).sub ((hΦ_int n).const_mul (2 * η n))) hptn
    have hsub_eq : (∫ ω, ((1 / 2 : ℝ) * ‖x n ω - xStar‖ ^ 2 - 2 * η n ^ 2 * M_b ^ 2) ∂ν) =
        (1 / 2 : ℝ) * (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂ν) - 2 * η n ^ 2 * M_b ^ 2 := by
      rw [integral_sub ((hdist_int n).const_mul (1 / 2 : ℝ))
          (integrable_const (2 * η n ^ 2 * M_b ^ 2)),
        integral_const_mul, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, one_mul]
    exact hsub_eq ▸ hl

private lemma weighted_tel_div_bound {A B_val C_inc γ n : ℝ}
    (hγ : 4 ≤ γ) (hn : 0 ≤ n) (hA : 0 ≤ A) (hC : 0 ≤ C_inc)
    (hle : ((n + γ - 1) * (n + γ - 2)) * B_val ≤ (γ - 1) * (γ - 2) * A + n * C_inc) :
    B_val ≤ 4 * (γ - 1) * (γ - 2) * A / (n + γ) ^ 2 + 4 * C_inc / (n + γ) := by
  have hng : 0 < n + γ := by linarith
  have hwn_lb : (n + γ) ^ 2 / 4 ≤ (n + γ - 1) * (n + γ - 2) := by nlinarith
  have hwn_pos : 0 < (n + γ - 1) * (n + γ - 2) := by
    have : 0 < (n + γ) ^ 2 / 4 := by positivity
    linarith
  have hg12_nn : 0 ≤ (γ - 1) * (γ - 2) := by nlinarith
  have hnum : (n + γ - 1) * (n + γ - 2) * B_val ≤
      (γ - 1) * (γ - 2) * A + (n + γ) * C_inc := by
    have h2 : n * C_inc ≤ (n + γ) * C_inc :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by linarith)) hC
    linarith
  have hrhs_nn : 0 ≤ 4 * (γ - 1) * (γ - 2) * A / (n + γ) ^ 2 + 4 * C_inc / (n + γ) := by
    have h1 : 0 ≤ 4 * (γ - 1) * (γ - 2) * A / (n + γ) ^ 2 :=
      div_nonneg (by nlinarith) (sq_nonneg _)
    have h2 : 0 ≤ 4 * C_inc / (n + γ) := div_nonneg (by linarith) hng.le
    linarith
  have h_rhs : (n + γ) ^ 2 / 4 * (4 * (γ - 1) * (γ - 2) * A / (n + γ) ^ 2 + 4 * C_inc / (n + γ)) =
      (γ - 1) * (γ - 2) * A + (n + γ) * C_inc := by
    have hng0 : n + γ ≠ 0 := hng.ne'
    field_simp
  have hscale : (n + γ - 1) * (n + γ - 2) * B_val ≤ (n + γ - 1) * (n + γ - 2) *
      (4 * (γ - 1) * (γ - 2) * A / (n + γ) ^ 2 + 4 * C_inc / (n + γ)) :=
    hnum.trans (h_rhs.symm.le.trans (mul_le_mul_of_nonneg_right hwn_lb hrhs_nn))
  exact le_of_mul_le_mul_left hscale hwn_pos

private lemma iterate_markovOperator_indicator_eq_mix [Fintype S] [MeasurableSingletonClass S]
    (K : Kernel S S) [IsMarkovKernel K]
    (p : S → ℝ) (s : S) (τ : ℕ) :
    (∑ s₀ : S, p s₀ * ((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) s₀)) =
      ((fun q ↦ FiniteProbability.mix q (fun u v ↦ (K u).real {v}))^[τ] p) s := by
  induction τ generalizing p with
  | zero =>
    simp only [Function.iterate_zero_apply]
    classical
    rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hb
      simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hb)]
    · intro hs; exact False.elim (hs (Finset.mem_univ s))
  | succ τ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    have hstep : ∀ s₀ : S,
        markovOperator K ((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ)))) s₀ =
          ∑ t : S, (K s₀).real {t} *
            ((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) t) := by
      intro s₀
      simp only [markovOperator]
      rw [integral_fintype]
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [smul_eq_mul]
      · exact Integrable.of_finite
    simp_rw [hstep, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hmix : ∑ t : S, (∑ s₀ : S, p s₀ * ((K s₀).real {t} *
        ((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) t))) =
        ∑ t : S, (FiniteProbability.mix p (fun u v ↦ (K u).real {v}) t) *
          ((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) t) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [FiniteProbability.mix, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₀ _ ↦ by ring
    rw [hmix]
    exact ih _

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace S] in
private lemma finite_markovianSA_lag_bound {g : E → S → E} {xStar : E} {L_g σ_g η₀ : ℝ}
    (hL_g : 0 ≤ L_g) (hσ_g : 0 ≤ σ_g) (hη₀ : 0 ≤ η₀)
    (hg_bound : ∀ v s, ‖g v s‖ ≤ L_g * ‖v - xStar‖ + σ_g)
    (x₀ : E) (m τ : ℕ) (hτ : (τ : ℝ) * η₀ * L_g ≤ 1 / 2) (ω : ℕ → S) :
    ‖markovianSA g (fun _ ↦ η₀) x₀ (m + τ) ω - markovianSA g (fun _ ↦ η₀) x₀ m ω‖ ≤
      2 * (τ : ℝ) * η₀ * (L_g * ‖markovianSA g (fun _ ↦ η₀) x₀ m ω - xStar‖ + σ_g) := by
  let x := markovianSA g (fun _ ↦ η₀) x₀
  induction τ with
  | zero => simp
  | succ t ih =>
    have ht : (t : ℝ) * η₀ * L_g ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ t) hη₀)
        hL_g).trans hτ
    have ih_t := ih ht
    have htri : ‖x (m + t) ω - xStar‖ ≤ ‖x m ω - xStar‖ + ‖x (m + t) ω - x m ω‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (x (m + t) ω - x m ω) (x m ω - xStar) |>.trans_eq (add_comm _ _)
    have hstep : ‖x (m + (t + 1)) ω - x (m + t) ω‖ ≤ η₀ * (L_g * ‖x (m + t) ω - xStar‖ + σ_g) := by
      change ‖markovianSA g (fun _ ↦ η₀) x₀ (m + t + 1) ω -
          markovianSA g (fun _ ↦ η₀) x₀ (m + t) ω‖ ≤ _
      rw [markovianSA_succ, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hη₀]
      exact mul_le_mul_of_nonneg_left (hg_bound _ _) hη₀
    have hcomb : ‖x (m + (t + 1)) ω - x m ω‖ ≤
        (1 + η₀ * L_g) * ‖x (m + t) ω - x m ω‖ + η₀ * (L_g * ‖x m ω - xStar‖ + σ_g) := by
      calc ‖x (m + (t + 1)) ω - x m ω‖
          ≤ ‖x (m + t) ω - x m ω‖ + ‖x (m + (t + 1)) ω - x (m + t) ω‖ := by
            simpa only [sub_add_sub_cancel] using
              norm_add_le (x (m + (t + 1)) ω - x (m + t) ω) (x (m + t) ω - x m ω) |>.trans_eq
                (add_comm _ _)
        _ ≤ ‖x (m + t) ω - x m ω‖ + η₀ * (L_g * ‖x (m + t) ω - xStar‖ + σ_g) :=
            add_le_add le_rfl hstep
        _ ≤ ‖x (m + t) ω - x m ω‖ +
              η₀ * (L_g * (‖x m ω - xStar‖ + ‖x (m + t) ω - x m ω‖) + σ_g) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left htri hL_g) le_rfl) hη₀)
        _ = (1 + η₀ * L_g) * ‖x (m + t) ω - x m ω‖ + η₀ * (L_g * ‖x m ω - xStar‖ + σ_g) := by
            ring
    have h2t : 2 * (t : ℝ) * η₀ * L_g ≤ 1 := by
      have : ((t : ℝ) + 1) * η₀ * L_g ≤ 1 / 2 := by exact_mod_cast hτ
      nlinarith [mul_nonneg hη₀ hL_g]
    have hscale : (1 + η₀ * L_g) * (2 * (t : ℝ) * η₀) + η₀ ≤ 2 * ((t : ℝ) + 1) * η₀ := by
      nlinarith [h2t, hη₀]
    calc ‖x (m + (t + 1)) ω - x m ω‖
        ≤ (1 + η₀ * L_g) * ‖x (m + t) ω - x m ω‖ + η₀ * (L_g * ‖x m ω - xStar‖ + σ_g) := hcomb
      _ ≤ (1 + η₀ * L_g) * (2 * (t : ℝ) * η₀ * (L_g * ‖x m ω - xStar‖ + σ_g)) +
            η₀ * (L_g * ‖x m ω - xStar‖ + σ_g) :=
          add_le_add (mul_le_mul_of_nonneg_left ih_t (by positivity)) le_rfl
      _ = ((1 + η₀ * L_g) * (2 * (t : ℝ) * η₀) + η₀) * (L_g * ‖x m ω - xStar‖ + σ_g) := by ring
      _ ≤ 2 * ((t : ℝ) + 1) * η₀ * (L_g * ‖x m ω - xStar‖ + σ_g) :=
          mul_le_mul_of_nonneg_right hscale (add_nonneg (mul_nonneg hL_g (norm_nonneg _)) hσ_g)
      _ = 2 * ((t + 1 : ℕ) : ℝ) * η₀ * (L_g * ‖x m ω - xStar‖ + σ_g) := by push_cast; ring

private lemma doeblin_quad_scalar
    {κ η₀ L_g σ_g δ d_cur d_lag B_lin R_mix : ℝ} {τ : ℕ}
    (hκ : 0 < κ) (hη₀ : 0 < η₀) (hL_g : 0 ≤ L_g) (hσ_g : 0 ≤ σ_g)
    (hδ1 : δ ≤ 1) (hcur_nn : 0 ≤ d_cur) (hlag_nn : 0 ≤ d_lag)
    (hlag : 4 * (τ : ℝ) * η₀ * L_g ≤ 1)
    (hstep : 2 * η₀ * L_g ^ 2 + 48 * (τ : ℝ) * η₀ * L_g ^ 2 + 16 * (1 - δ) ^ τ * L_g ≤ 3 * κ / 4)
    (hdlag_le : d_lag ≤ 2 * d_cur + 4 * (τ : ℝ) * η₀ * σ_g)
    (hB_def : B_lin = 2 * η₀ * (40 * (τ : ℝ) * η₀ * L_g * σ_g) +
      8 * η₀ * (1 - δ) ^ τ * (16 * (τ : ℝ) * η₀ * L_g * σ_g + 2 * σ_g))
    (hR_def : R_mix = 2 * η₀ ^ 2 * σ_g ^ 2 + 32 * (τ : ℝ) * η₀ ^ 2 * σ_g ^ 2 +
      4 * η₀ * (1 - δ) ^ τ * (16 * (τ : ℝ) * η₀ * σ_g + 4 * σ_g) * (4 * (τ : ℝ) * η₀ * σ_g) +
      B_lin ^ 2 / (κ * η₀)) :
    (1 - 2 * κ * η₀ + 2 * η₀ ^ 2 * L_g ^ 2) * d_cur ^ 2 + 2 * η₀ ^ 2 * σ_g ^ 2 +
      2 * η₀ * (2 * L_g * (2 * (τ : ℝ) * η₀ * (L_g * d_lag + σ_g)) * d_cur +
        2 * (L_g * d_lag + σ_g) * (2 * (τ : ℝ) * η₀ * (L_g * d_lag + σ_g))) +
      2 * η₀ * (2 * (1 - δ) ^ τ * (L_g * d_lag + σ_g) * d_lag) ≤
    (1 - κ * η₀) * d_cur ^ 2 + R_mix := by
  have hLdl : L_g * d_lag + σ_g ≤ 2 * L_g * d_cur + 2 * σ_g := by
    calc L_g * d_lag + σ_g ≤ L_g * (2 * d_cur + 4 * (τ : ℝ) * η₀ * σ_g) + σ_g := by gcongr
      _ = 2 * L_g * d_cur + (4 * (τ : ℝ) * η₀ * L_g + 1) * σ_g := by ring
      _ ≤ 2 * L_g * d_cur + (1 + 1) * σ_g := by gcongr
      _ = 2 * L_g * d_cur + 2 * σ_g := by ring
  have h_delta : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have h_tau1 : 2 * L_g * (2 * (τ : ℝ) * η₀ * (L_g * d_lag + σ_g)) * d_cur ≤
      8 * (τ : ℝ) * η₀ * L_g ^ 2 * d_cur ^ 2 + 8 * (τ : ℝ) * η₀ * L_g * σ_g * d_cur := by
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hLdl (by positivity : 0 ≤ 2 * (τ : ℝ) * η₀))
      (by positivity : 0 ≤ 2 * L_g)
    have h2 := mul_le_mul_of_nonneg_right this hcur_nn
    linarith
  have h_tau2 : 2 * (L_g * d_lag + σ_g) * (2 * (τ : ℝ) * η₀ * (L_g * d_lag + σ_g)) ≤
      16 * (τ : ℝ) * η₀ * L_g ^ 2 * d_cur ^ 2 + 32 * (τ : ℝ) * η₀ * L_g * σ_g * d_cur +
        16 * (τ : ℝ) * η₀ * σ_g ^ 2 := by
    have hsq : (L_g * d_lag + σ_g) ^ 2 ≤ (2 * L_g * d_cur + 2 * σ_g) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hLdl 2
    have h1 : 2 * (L_g * d_lag + σ_g) * (2 * (τ : ℝ) * η₀ * (L_g * d_lag + σ_g)) =
        4 * (τ : ℝ) * η₀ * (L_g * d_lag + σ_g) ^ 2 := by ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * (τ : ℝ) * η₀)
    linarith
  have h_mix_t : 2 * η₀ * (2 * (1 - δ) ^ τ * (L_g * d_lag + σ_g) * d_lag) ≤
      16 * η₀ * (1 - δ) ^ τ * L_g * d_cur ^ 2 +
        8 * η₀ * (1 - δ) ^ τ * (16 * (τ : ℝ) * η₀ * L_g * σ_g + 2 * σ_g) * d_cur +
        4 * η₀ * (1 - δ) ^ τ * (16 * (τ : ℝ) * η₀ * σ_g + 4 * σ_g) * (4 * (τ : ℝ) * η₀ * σ_g) := by
    have hprod : (L_g * d_lag + σ_g) * d_lag ≤
        (2 * L_g * d_cur + 2 * σ_g) * (2 * d_cur + 4 * (τ : ℝ) * η₀ * σ_g) :=
      mul_le_mul hLdl hdlag_le hlag_nn (by positivity)
    have h_mix1 := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2 * η₀ * (2 * (1 - δ) ^ τ))
    have hcalc : 2 * η₀ * (2 * (1 - δ) ^ τ) *
        ((2 * L_g * d_cur + 2 * σ_g) * (2 * d_cur + 4 * (τ : ℝ) * η₀ * σ_g)) =
        16 * η₀ * (1 - δ) ^ τ * L_g * d_cur ^ 2 +
          8 * η₀ * (1 - δ) ^ τ * (4 * (τ : ℝ) * η₀ * L_g * σ_g + 2 * σ_g) * d_cur +
          32 * η₀ * (1 - δ) ^ τ * (τ : ℝ) * η₀ * σ_g ^ 2 := by ring
    have hle1 : 8 * η₀ * (1 - δ) ^ τ * (4 * (τ : ℝ) * η₀ * L_g * σ_g + 2 * σ_g) * d_cur ≤
        8 * η₀ * (1 - δ) ^ τ * (16 * (τ : ℝ) * η₀ * L_g * σ_g + 2 * σ_g) * d_cur := by
      have h416 : (4 : ℝ) ≤ 16 := by norm_num
      gcongr
    have hle2 : 32 * η₀ * (1 - δ) ^ τ * (τ : ℝ) * η₀ * σ_g ^ 2 ≤
        4 * η₀ * (1 - δ) ^ τ * (16 * (τ : ℝ) * η₀ * σ_g + 4 * σ_g) * (4 * (τ : ℝ) * η₀ * σ_g) := by
      have h_pos1 : 0 ≤ 256 * η₀ * (1 - δ) ^ τ * ((τ : ℝ) * η₀) ^ 2 * σ_g ^ 2 := by positivity
      have h_pos2 : 0 ≤ 32 * η₀ * (1 - δ) ^ τ * (τ : ℝ) * η₀ * σ_g ^ 2 := by positivity
      have h_eq : 4 * η₀ * (1 - δ) ^ τ * (16 * (τ : ℝ) * η₀ * σ_g + 4 * σ_g) *
          (4 * (τ : ℝ) * η₀ * σ_g) =
          256 * η₀ * (1 - δ) ^ τ * ((τ : ℝ) * η₀) ^ 2 * σ_g ^ 2 +
          64 * η₀ * (1 - δ) ^ τ * (τ : ℝ) * η₀ * σ_g ^ 2 := by ring
      linarith
    have h_mix_eq : 2 * η₀ * (2 * (1 - δ) ^ τ * (L_g * d_lag + σ_g) * d_lag) =
        2 * η₀ * (2 * (1 - δ) ^ τ) * ((L_g * d_lag + σ_g) * d_lag) := by ring
    rw [h_mix_eq]
    exact (h_mix1.trans_eq hcalc).trans (add_le_add (add_le_add le_rfl hle1) hle2)
  have hyoung_lin : B_lin * d_cur ≤ (κ * η₀ / 4) * d_cur ^ 2 + B_lin ^ 2 / (κ * η₀) := by
    have hsq : 0 ≤ (κ * η₀ * d_cur - 2 * B_lin) ^ 2 := sq_nonneg _
    have hpos : 0 < 4 * κ * η₀ := by positivity
    have hkη0 : κ * η₀ ≠ 0 := (mul_pos hκ hη₀).ne'
    have h1 : 4 * κ * η₀ * ((κ * η₀ / 4) * d_cur ^ 2) = (κ * η₀ * d_cur) ^ 2 := by ring
    have h2 : 4 * κ * η₀ * (B_lin ^ 2 / (κ * η₀)) = (2 * B_lin) ^ 2 := by field_simp; ring
    have h3 : 4 * κ * η₀ * (B_lin * d_cur) = 2 * (κ * η₀ * d_cur) * (2 * B_lin) := by ring
    have h4 : (κ * η₀ * d_cur - 2 * B_lin) ^ 2 =
        (κ * η₀ * d_cur) ^ 2 - 2 * (κ * η₀ * d_cur) * (2 * B_lin) + (2 * B_lin) ^ 2 := by ring
    have hmul : 4 * κ * η₀ * (B_lin * d_cur) ≤
        4 * κ * η₀ * ((κ * η₀ / 4) * d_cur ^ 2 + B_lin ^ 2 / (κ * η₀)) := by
      rw [mul_add]; linarith
    exact le_of_mul_le_mul_left hmul hpos
  have hcoef_cur : 2 * η₀ ^ 2 * L_g ^ 2 + 48 * (τ : ℝ) * η₀ ^ 2 * L_g ^ 2 +
      16 * η₀ * (1 - δ) ^ τ * L_g + κ * η₀ / 4 ≤ κ * η₀ := by
    have h1 := mul_le_mul_of_nonneg_right hstep hη₀.le
    linarith
  have hsq_nonpos : (2 * η₀ ^ 2 * L_g ^ 2 + 48 * (τ : ℝ) * η₀ ^ 2 * L_g ^ 2 +
      16 * η₀ * (1 - δ) ^ τ * L_g + κ * η₀ / 4 - κ * η₀) * d_cur ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have h_tau_comb :
      2 * η₀ * (2 * L_g * (2 * (τ : ℝ) * η₀ * (L_g * d_lag + σ_g)) * d_cur +
        2 * (L_g * d_lag + σ_g) * (2 * (τ : ℝ) * η₀ * (L_g * d_lag + σ_g))) ≤
      48 * (τ : ℝ) * η₀ ^ 2 * L_g ^ 2 * d_cur ^ 2 +
        2 * η₀ * (40 * (τ : ℝ) * η₀ * L_g * σ_g) * d_cur +
        32 * (τ : ℝ) * η₀ ^ 2 * σ_g ^ 2 := by
    have hsum_tau := add_le_add h_tau1 h_tau2
    have hm := mul_le_mul_of_nonneg_left hsum_tau (by positivity : 0 ≤ 2 * η₀)
    linarith
  have h_all := add_le_add (add_le_add h_tau_comb h_mix_t) hyoung_lin
  have hexp_l : (1 - 2 * κ * η₀ + 2 * η₀ ^ 2 * L_g ^ 2) * d_cur ^ 2 + 2 * η₀ ^ 2 * σ_g ^ 2 +
      (48 * (τ : ℝ) * η₀ ^ 2 * L_g ^ 2 * d_cur ^ 2 +
        2 * η₀ * (40 * (τ : ℝ) * η₀ * L_g * σ_g) * d_cur +
        32 * (τ : ℝ) * η₀ ^ 2 * σ_g ^ 2 +
        (16 * η₀ * (1 - δ) ^ τ * L_g * d_cur ^ 2 +
          8 * η₀ * (1 - δ) ^ τ * (16 * (τ : ℝ) * η₀ * L_g * σ_g + 2 * σ_g) * d_cur +
          4 * η₀ * (1 - δ) ^ τ * (16 * (τ : ℝ) * η₀ * σ_g + 4 * σ_g) *
            (4 * (τ : ℝ) * η₀ * σ_g)) +
        ((κ * η₀ / 4) * d_cur ^ 2 + B_lin ^ 2 / (κ * η₀))) =
      (2 * η₀ ^ 2 * L_g ^ 2 + 48 * (τ : ℝ) * η₀ ^ 2 * L_g ^ 2 +
        16 * η₀ * (1 - δ) ^ τ * L_g + κ * η₀ / 4 - κ * η₀) * d_cur ^ 2 +
        (1 - κ * η₀) * d_cur ^ 2 + R_mix + B_lin * d_cur := by
    rw [hR_def, hB_def]; ring
  linarith

end Helpers

/-! ### 1. Poisson-equation constant-step Markovian stochastic approximation -/

/-- **Constant-step Markovian stochastic approximation via the Poisson equation.** Let
`x (n + 1) = x n - η₀ • g (x n) (ω n)` be driven by the Markov trajectory `ω` under
`markovTrajectoryMeasure K μ`. Suppose the stationary drift `F` is `κ`-strongly coercive at
`xStar`, `‖g v s‖ ≤ L_g ‖v - xStar‖ + σ_g`, and the vector Poisson potential `b : E → S → E`
satisfies `b v s - ∫ y, b v y ∂K s = g v s - F v` with uniform bound `‖b v s‖ ≤ M_b` and
Lipschitz condition `‖b u s - b v s‖ ≤ L_b ‖u - v‖`. Then for small `0 < η₀`, the expected
squared distance decays geometrically up to an explicit `O(η₀)` Markovian mixing-and-noise
floor. This differs from [srikant2019] by using an explicit Hilbert-space Poisson potential
decomposition on `markovTrajectoryMeasure K μ`. -/
@[main_result, cite srikant2019 "Theorem 7, finite-time Markovian linear SA" (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := lastIterate)
    (rate := "Geometric decay plus O(η) Markovian floor")]
theorem markovian_sa_poisson_const_step_mean_square_le
    {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K] (μ : Measure S) [IsProbabilityMeasure μ]
    {g : E → S → E} {F : E → E} {b : E → S → E} {xStar : E}
    {κ L_g σ_g M_b L_b η₀ : ℝ}
    (hκ : 0 < κ) (hL_g : 0 ≤ L_g) (hσ_g : 0 ≤ σ_g) (hM_b : 0 ≤ M_b) (hL_b : 0 ≤ L_b)
    (hη₀ : 0 < η₀)
    (hg_m : Measurable (Function.uncurry g))
    (hb_m : Measurable (Function.uncurry b))
    (hmono : ∀ v, κ * ‖v - xStar‖ ^ 2 ≤ ⟪F v, v - xStar⟫_ℝ)
    (hg_bound : ∀ v s, ‖g v s‖ ≤ L_g * ‖v - xStar‖ + σ_g)
    (hpoisson : ∀ v s, b v s - (∫ y, b v y ∂K s) = g v s - F v)
    (hb_bound : ∀ v s, ‖b v s‖ ≤ M_b)
    (hb_lip : ∀ u v s, ‖b u s - b v s‖ ≤ L_b * ‖u - v‖)
    (hstep1 : 4 * η₀ * (L_g ^ 2 + L_b * L_g) ≤ κ)
    (hstep2 : η₀ * κ ≤ 1)
    (hstep3 : η₀ * L_g ≤ 1)
    (x₀ : E) (n : ℕ) :
    let ν := markovTrajectoryMeasure K μ
    let x := markovianSA g (fun _ ↦ η₀) x₀
    (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂ν) ≤
      2 * (1 - κ * η₀) ^ n * (‖x₀ - xStar‖ ^ 2 + 2 * η₀ * ‖x₀ - xStar‖ * M_b) +
        4 * η₀ * (σ_g ^ 2 + M_b * σ_g) / κ +
        2 * η₀ ^ 2 * (16 * κ * M_b ^ 2 + κ * M_b * σ_g +
          8 * (L_b ^ 2 * σ_g ^ 2 + M_b ^ 2 * L_g ^ 2) / κ) / κ +
        4 * η₀ ^ 2 * M_b ^ 2 := by
  let ν := markovTrajectoryMeasure K μ
  let x := markovianSA g (fun _ ↦ η₀) x₀
  classical
  let Φ (j : ℕ) (ω : ℕ → S) : ℝ := ⟪x j ω - xStar, b (x j ω) (ω j)⟫_ℝ
  let V (j : ℕ) : ℝ := ∫ ω, (‖x j ω - xStar‖ ^ 2 - 2 * η₀ * Φ j ω) ∂ν
  let R : ℝ := 2 * η₀ ^ 2 * (σ_g ^ 2 + M_b * σ_g) +
    η₀ ^ 3 * (16 * κ * M_b ^ 2 + κ * M_b * σ_g +
      8 * (L_b ^ 2 * σ_g ^ 2 + M_b ^ 2 * L_g ^ 2) / κ)
  have hη_pos : ∀ _ : ℕ, 0 < η₀ := fun _ ↦ hη₀
  have hη_nn : ∀ _ : ℕ, (0 : ℝ) ≤ η₀ := fun _ ↦ hη₀.le
  have hrec (k : ℕ) : V (k + 1) ≤ (1 - κ * η₀) * V k + R :=
    markovianSA_poisson_one_step K μ hκ hL_g hσ_g hM_b hL_b hg_m hb_m hmono hg_bound
      hpoisson hb_bound hb_lip hη_pos x₀ k hstep1 hstep3
      ⟨le_of_eq (sub_self η₀).symm, by rw [sub_self]; positivity⟩
  have hq0 : 0 ≤ 1 - κ * η₀ := by linarith
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hgeom : ∀ k : ℕ, V k ≤ (1 - κ * η₀) ^ k * V 0 + R / (κ * η₀) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul]
      linarith [div_nonneg hR0 (mul_pos hκ hη₀).le]
    | succ k ih =>
      have hk := (hrec k).trans (add_le_add (mul_le_mul_of_nonneg_left ih hq0) le_rfl)
      refine hk.trans_eq ?_
      have hne : κ * η₀ ≠ 0 := (mul_pos hκ hη₀).ne'
      field_simp; ring
  obtain ⟨hV0, hVn_lb⟩ := markovianSA_poisson_V_bounds K μ hL_g hσ_g hM_b hg_m hb_m
    hg_bound hb_bound hη_nn x₀ n
  have hV_comb : V n ≤ (1 - κ * η₀) ^ n * (‖x₀ - xStar‖ ^ 2 + 2 * η₀ * ‖x₀ - xStar‖ * M_b) +
      R / (κ * η₀) := by
    refine (hgeom n).trans ?_; gcongr
  have hR_div : 2 * (R / (κ * η₀)) =
      4 * η₀ * (σ_g ^ 2 + M_b * σ_g) / κ +
        2 * η₀ ^ 2 * (16 * κ * M_b ^ 2 + κ * M_b * σ_g +
          8 * (L_b ^ 2 * σ_g ^ 2 + M_b ^ 2 * L_g ^ 2) / κ) / κ := by
    dsimp [R]; have hk0 : κ ≠ 0 := hκ.ne'; have hη0 : η₀ ≠ 0 := hη₀.ne'; field_simp; ring
  linarith [hVn_lb.trans hV_comb, hR_div]

/-! ### 2. Poisson-equation diminishing-step Markovian stochastic approximation -/

/-- **Diminishing-step `O(1 / T)` Markovian stochastic approximation via the Poisson equation.**
With inverse-linear stepsizes `η n = 2 / (κ * (n + γ))` (`γ ≥ 4`) satisfying the same one-step
stability conditions at `n = 0`, the expected squared distance `E[‖x n - xStar‖²]` decays at the
exact rate `O(1 / (n + γ))`. This differs from [srikant2019] by covering diminishing
inverse-linear stepsizes in general real Hilbert spaces via weighted Poisson-Lyapunov
telescoping. -/
@[main_result, cite srikant2019 "Theorem 7, Markovian SA" (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := lastIterate)
    (rate := "O(1/T)")]
theorem markovian_sa_poisson_diminishing_mean_square_le
    {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K] (μ : Measure S) [IsProbabilityMeasure μ]
    {g : E → S → E} {F : E → E} {b : E → S → E} {xStar : E}
    {κ L_g σ_g M_b L_b γ : ℝ}
    (hκ : 0 < κ) (hL_g : 0 ≤ L_g) (hσ_g : 0 ≤ σ_g) (hM_b : 0 ≤ M_b) (hL_b : 0 ≤ L_b)
    (hγ : 4 ≤ γ)
    (hg_m : Measurable (Function.uncurry g))
    (hb_m : Measurable (Function.uncurry b))
    (hmono : ∀ v, κ * ‖v - xStar‖ ^ 2 ≤ ⟪F v, v - xStar⟫_ℝ)
    (hg_bound : ∀ v s, ‖g v s‖ ≤ L_g * ‖v - xStar‖ + σ_g)
    (hpoisson : ∀ v s, b v s - (∫ y, b v y ∂K s) = g v s - F v)
    (hb_bound : ∀ v s, ‖b v s‖ ≤ M_b)
    (hb_lip : ∀ u v s, ‖b u s - b v s‖ ≤ L_b * ‖u - v‖)
    (hstep1 : 4 * (2 / (κ * γ)) * (L_g ^ 2 + L_b * L_g) ≤ κ)
    (hstep3 : (2 / (κ * γ)) * L_g ≤ 1)
    (x₀ : E) (n : ℕ) :
    let ν := markovTrajectoryMeasure K μ
    let η : ℕ → ℝ := fun k ↦ 2 / (κ * ((k : ℝ) + γ))
    let x := markovianSA g η x₀
    let C_inc : ℝ := 8 * (σ_g ^ 2 + M_b * σ_g) / κ ^ 2 +
      8 * (16 * κ * M_b ^ 2 + κ * M_b * σ_g +
        8 * (L_b ^ 2 * σ_g ^ 2 + M_b ^ 2 * L_g ^ 2) / κ) / (κ ^ 3 * γ)
    (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂ν) ≤
      8 * (γ - 1) * (γ - 2) * (‖x₀ - xStar‖ ^ 2 + 2 * (2 / (κ * γ)) * ‖x₀ - xStar‖ * M_b) /
          (((n : ℝ) + γ) ^ 2) +
        8 * C_inc / ((n : ℝ) + γ) + 4 * η n ^ 2 * M_b ^ 2 := by
  let ν := markovTrajectoryMeasure K μ
  let η : ℕ → ℝ := fun k ↦ 2 / (κ * ((k : ℝ) + γ))
  let x := markovianSA g η x₀
  let Φ (j : ℕ) (ω : ℕ → S) : ℝ := ⟪x j ω - xStar, b (x j ω) (ω j)⟫_ℝ
  let V (j : ℕ) : ℝ := ∫ ω, (‖x j ω - xStar‖ ^ 2 - 2 * η j * Φ j ω) ∂ν
  let c1 : ℝ := σ_g ^ 2 + M_b * σ_g
  let c2 : ℝ := 16 * κ * M_b ^ 2 + κ * M_b * σ_g + 8 * (L_b ^ 2 * σ_g ^ 2 + M_b ^ 2 * L_g ^ 2) / κ
  let C_inc : ℝ := 8 * c1 / κ ^ 2 + 8 * c2 / (κ ^ 3 * γ)
  have hc1 : 0 ≤ c1 := by dsimp [c1]; positivity
  have hc2 : 0 ≤ c2 := by dsimp [c2]; positivity
  have hη_pos : ∀ k : ℕ, 0 < η k := fun k ↦ by dsimp [η]; positivity
  have hη_nn : ∀ k : ℕ, 0 ≤ η k := fun k ↦ (hη_pos k).le
  have hη_le0 : ∀ k : ℕ, η k ≤ 2 / (κ * γ) := fun k ↦ by
    dsimp [η]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
      gcongr; exact le_add_of_nonneg_left (Nat.cast_nonneg k))
  let w (j : ℕ) : ℝ := ((j : ℝ) + γ - 1) * ((j : ℝ) + γ - 2)
  have hrec (k : ℕ) : w (k + 1) * V (k + 1) ≤ w k * V k + C_inc := by
    have hs1 : 4 * η k * (L_g ^ 2 + L_b * L_g) ≤ κ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hη_le0 k) (by norm_num))
        (by positivity)).trans hstep1
    have hs3 : η k * L_g ≤ 1 :=
      (mul_le_mul_of_nonneg_right (hη_le0 k) hL_g).trans hstep3
    have hdiff : 0 ≤ η k - η (k + 1) ∧ η k - η (k + 1) ≤ κ * η k ^ 2 / 2 := by
      dsimp [η]; push_cast
      have hk0 : 0 < (k : ℝ) + γ := by positivity
      have hk1 : 0 < (k : ℝ) + 1 + γ := by positivity
      have hκ0 : κ ≠ 0 := hκ.ne'
      constructor
      · rw [sub_nonneg]; gcongr; linarith
      · have heq : 2 / (κ * ((k : ℝ) + γ)) - 2 / (κ * ((k : ℝ) + 1 + γ)) =
            2 / (κ * ((k : ℝ) + γ) * ((k : ℝ) + 1 + γ)) := by field_simp; ring
        have heq2 : κ * (2 / (κ * ((k : ℝ) + γ))) ^ 2 / 2 =
            2 / (κ * ((k : ℝ) + γ) * ((k : ℝ) + γ)) := by field_simp
        rw [heq, heq2]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h1 := markovianSA_poisson_one_step K μ hκ hL_g hσ_g hM_b hL_b hg_m hb_m hmono hg_bound
      hpoisson hb_bound hb_lip hη_pos x₀ k hs1 hs3 hdiff
    have hw_eq : w (k + 1) = ((k : ℝ) + γ) * ((k : ℝ) + γ - 1) := by
      dsimp [w]; push_cast; ring
    have hw_nn : 0 ≤ w (k + 1) := by
      rw [hw_eq]; have : 0 ≤ (k : ℝ) + γ - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      positivity
    have hmult := mul_le_mul_of_nonneg_left h1 hw_nn
    have hcoef : w (k + 1) * (1 - κ * η k) = w k := by
      rw [hw_eq]; dsimp [η, w]
      have hk0 : (k : ℝ) + γ ≠ 0 := by positivity
      have hκ0 : κ ≠ 0 := hκ.ne'
      field_simp
    have hnoise_b : w (k + 1) * (2 * η k ^ 2 * c1 + η k ^ 3 * c2) ≤ C_inc := by
      rw [hw_eq]
      have hkg : 0 < (k : ℝ) + γ := by positivity
      have hkg_ge : γ ≤ (k : ℝ) + γ := le_add_of_nonneg_left (Nat.cast_nonneg k)
      have hle1 : ((k : ℝ) + γ - 1) / ((k : ℝ) + γ) ≤ 1 := (div_le_one hkg).mpr (by linarith)
      have hsq : ((k : ℝ) + γ) * ((k : ℝ) + γ - 1) * (2 * η k ^ 2) ≤ 8 / κ ^ 2 := by
        dsimp [η]; have hκ0 : κ ≠ 0 := hκ.ne'; have hk0 : (k : ℝ) + γ ≠ 0 := hkg.ne'
        rw [show ((k : ℝ) + γ) * ((k : ℝ) + γ - 1) * (2 * (2 / (κ * ((k : ℝ) + γ))) ^ 2) =
          8 * (((k : ℝ) + γ - 1) / ((k : ℝ) + γ)) / κ ^ 2 by field_simp; ring]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg κ)
      have hcu : ((k : ℝ) + γ) * ((k : ℝ) + γ - 1) * η k ^ 3 ≤ 8 / (κ ^ 3 * γ) := by
        dsimp [η]; have hκ0 : κ ≠ 0 := hκ.ne'; have hk0 : (k : ℝ) + γ ≠ 0 := hkg.ne'
        rw [show ((k : ℝ) + γ) * ((k : ℝ) + γ - 1) * (2 / (κ * ((k : ℝ) + γ))) ^ 3 =
          8 * (((k : ℝ) + γ - 1) / ((k : ℝ) + γ)) / (κ ^ 3 * ((k : ℝ) + γ)) by field_simp; ring]
        have hden : κ ^ 3 * γ ≤ κ ^ 3 * ((k : ℝ) + γ) :=
          mul_le_mul_of_nonneg_left hkg_ge (pow_nonneg hκ.le 3)
        calc 8 * (((k : ℝ) + γ - 1) / ((k : ℝ) + γ)) / (κ ^ 3 * ((k : ℝ) + γ))
            ≤ 8 / (κ ^ 3 * ((k : ℝ) + γ)) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ ≤ 8 / (κ ^ 3 * γ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      have ht1 : ((k : ℝ) + γ) * ((k : ℝ) + γ - 1) * (2 * η k ^ 2 * c1) ≤ 8 * c1 / κ ^ 2 := by
        have hmul := (mul_le_mul_of_nonneg_right hsq hc1)
        exact (show ((k : ℝ) + γ) * ((k : ℝ) + γ - 1) * (2 * η k ^ 2 * c1) =
          ((k : ℝ) + γ) * ((k : ℝ) + γ - 1) * (2 * η k ^ 2) * c1 by ring).le.trans
            (hmul.trans_eq (by ring))
      have ht2 : ((k : ℝ) + γ) * ((k : ℝ) + γ - 1) * (η k ^ 3 * c2) ≤ 8 * c2 / (κ ^ 3 * γ) := by
        have hmul := (mul_le_mul_of_nonneg_right hcu hc2)
        exact (show ((k : ℝ) + γ) * ((k : ℝ) + γ - 1) * (η k ^ 3 * c2) =
          ((k : ℝ) + γ) * ((k : ℝ) + γ - 1) * η k ^ 3 * c2 by ring).le.trans
            (hmul.trans_eq (by ring))
      dsimp [C_inc]; linarith
    have hmul_eq : w (k + 1) * ((1 - κ * η k) * V k + (2 * η k ^ 2 * c1 + η k ^ 3 * c2)) =
        w k * V k + w (k + 1) * (2 * η k ^ 2 * c1 + η k ^ 3 * c2) := by
      rw [mul_add, ← mul_assoc, hcoef]
    change w (k + 1) * V (k + 1) ≤ w (k + 1) * ((1 - κ * η k) * V k +
      (2 * η k ^ 2 * c1 + η k ^ 3 * c2)) at hmult
    rw [hmul_eq] at hmult
    exact hmult.trans (add_le_add le_rfl hnoise_b)
  have htel : w n * V n ≤ w 0 * V 0 + (n : ℝ) * C_inc := by
    induction n with
    | zero => simp
    | succ k ih =>
      have hk := (hrec k).trans (add_le_add ih le_rfl)
      refine hk.trans_eq ?_; push_cast; ring
  obtain ⟨hV0, hVn_lb⟩ := markovianSA_poisson_V_bounds K μ hL_g hσ_g hM_b hg_m hb_m
    hg_bound hb_bound hη_nn x₀ n
  have hw0_nn : 0 ≤ w 0 := by dsimp [w]; simp only [CharP.cast_eq_zero, zero_add]; nlinarith
  have hw0_eq : w 0 = (γ - 1) * (γ - 2) := by dsimp [w]; simp
  have hV0' : V 0 ≤ ‖x₀ - xStar‖ ^ 2 + 2 * (2 / (κ * γ)) * ‖x₀ - xStar‖ * M_b := by
    have hη0_eq : η 0 = 2 / (κ * γ) := by dsimp [η]; simp
    calc V 0 ≤ ‖x₀ - xStar‖ ^ 2 + 2 * η 0 * ‖x₀ - xStar‖ * M_b := hV0
      _ = ‖x₀ - xStar‖ ^ 2 + 2 * (2 / (κ * γ)) * ‖x₀ - xStar‖ * M_b := by rw [hη0_eq]
  have htel' : w n * V n ≤ (γ - 1) * (γ - 2) *
      (‖x₀ - xStar‖ ^ 2 + 2 * (2 / (κ * γ)) * ‖x₀ - xStar‖ * M_b) + (n : ℝ) * C_inc := by
    have hmul0 := mul_le_mul_of_nonneg_left hV0' hw0_nn
    rw [hw0_eq] at hmul0 htel
    exact htel.trans (add_le_add hmul0 le_rfl)
  have hVn_le := weighted_tel_div_bound
    (A := ‖x₀ - xStar‖ ^ 2 + 2 * (2 / (κ * γ)) * ‖x₀ - xStar‖ * M_b)
    (B_val := V n) (C_inc := C_inc) (γ := γ) (n := (n : ℝ)) hγ (Nat.cast_nonneg n) (by positivity)
    (by dsimp [C_inc]; positivity) htel'
  have hVn_lb' : (1 / 2 : ℝ) * (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂ν) - 2 * η n ^ 2 * M_b ^ 2 ≤ V n := hVn_lb
  have hscale :
      2 * (4 * (γ - 1) * (γ - 2) *
          (‖x₀ - xStar‖ ^ 2 + 2 * (2 / (κ * γ)) * ‖x₀ - xStar‖ * M_b) / ((n : ℝ) + γ) ^ 2 +
          4 * C_inc / ((n : ℝ) + γ)) =
        8 * (γ - 1) * (γ - 2) *
          (‖x₀ - xStar‖ ^ 2 + 2 * (2 / (κ * γ)) * ‖x₀ - xStar‖ * M_b) / ((n : ℝ) + γ) ^ 2 +
          8 * C_inc / ((n : ℝ) + γ) := by
    ring
  linarith [hVn_lb', hVn_le, hscale]

/-! ### 3. Finite-state Doeblin mixing constant-step Markovian SA -/

private lemma finite_doeblin_one_step
    {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K] (μ : Measure S) [IsProbabilityMeasure μ]
    {ν_dist q : S → ℝ} {δ : ℝ}
    (hK_s : ∀ s, (fun t ↦ (K s).real {t}) ∈ simplex S)
    (hν : ν_dist ∈ simplex S)
    (_hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hminor : ∀ s t, δ * ν_dist t ≤ (K s).real {t})
    (hq : FiniteProbability.IsInvariant (fun s t ↦ (K s).real {t}) q)
    {g : E → S → E} {xStar : E} {κ L_g σ_g η₀ : ℝ}
    (hκ : 0 < κ) (hL_g : 0 ≤ L_g) (hσ_g : 0 ≤ σ_g) (hη₀ : 0 < η₀)
    (hmono : ∀ v, κ * ‖v - xStar‖ ^ 2 ≤ ⟪∑ s : S, q s • g v s, v - xStar⟫_ℝ)
    (hg_bound : ∀ v s, ‖g v s‖ ≤ L_g * ‖v - xStar‖ + σ_g)
    (hg_lip : ∀ u v s, ‖g u s - g v s‖ ≤ L_g * ‖u - v‖)
    (τ : ℕ)
    (hlag : 4 * (τ : ℝ) * η₀ * L_g ≤ 1)
    (hmix : 16 * (1 - δ) ^ τ * L_g ≤ κ / 4)
    (hstep : 2 * η₀ * L_g ^ 2 + 48 * (τ : ℝ) * η₀ * L_g ^ 2 ≤ κ / 4)
    (x₀ : E) (j : ℕ) :
    let ν := markovTrajectoryMeasure K μ
    let x := markovianSA g (fun _ ↦ η₀) x₀
    let B_lin : ℝ := 80 * (τ : ℝ) * η₀ ^ 2 * L_g * σ_g +
      8 * η₀ * (1 - δ) ^ τ * (16 * (τ : ℝ) * η₀ * L_g * σ_g + 2 * σ_g)
    let R_mix : ℝ := 2 * η₀ ^ 2 * σ_g ^ 2 +
      32 * (τ : ℝ) * η₀ ^ 2 * σ_g ^ 2 +
      4 * η₀ * (1 - δ) ^ τ * (16 * (τ : ℝ) * η₀ * σ_g + 4 * σ_g) * (4 * (τ : ℝ) * η₀ * σ_g) +
      B_lin ^ 2 / (κ * η₀)
    (∫ ω, ‖x (τ + (j + 1)) ω - xStar‖ ^ 2 ∂ν) ≤
      (1 - κ * η₀) * (∫ ω, ‖x (τ + j) ω - xStar‖ ^ 2 ∂ν) + R_mix := by
  let ν := markovTrajectoryMeasure K μ
  let x := markovianSA g (fun _ ↦ η₀) x₀
  classical
  let F : E → E := fun v ↦ ∑ s : S, q s • g v s
  let Krow : S → S → ℝ := fun s t ↦ (K s).real {t}
  let B_lin : ℝ := 80 * (τ : ℝ) * η₀ ^ 2 * L_g * σ_g +
    8 * η₀ * (1 - δ) ^ τ * (16 * (τ : ℝ) * η₀ * L_g * σ_g + 2 * σ_g)
  let R_mix : ℝ := 2 * η₀ ^ 2 * σ_g ^ 2 +
    32 * (τ : ℝ) * η₀ ^ 2 * σ_g ^ 2 +
    4 * η₀ * (1 - δ) ^ τ * (16 * (τ : ℝ) * η₀ * σ_g + 4 * σ_g) * (4 * (τ : ℝ) * η₀ * σ_g) +
    B_lin ^ 2 / (κ * η₀)
  have hη_nn : ∀ _ : ℕ, (0 : ℝ) ≤ η₀ := fun _ ↦ hη₀.le
  have hg_m : Measurable (Function.uncurry g) := by
    have heq : Function.uncurry g = fun p : E × S ↦ ∑ s : S,
        Set.indicator (Prod.snd ⁻¹' {s}) (fun p ↦ g p.1 s) p := by
      ext ⟨v, s⟩
      simp only [Function.uncurry_apply_pair]
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ ht
        simp [Ne.symm ht]
      · intro hs; exact False.elim (hs (Finset.mem_univ s))
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
    have hcont : Continuous (fun v ↦ g v s) := by
      rw [continuous_iff_continuousAt]
      intro v
      refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
      refine ⟨ε / (L_g + 1), by positivity, fun {u} hu ↦ ?_⟩
      calc dist (g u s) (g v s) = ‖g u s - g v s‖ := dist_eq_norm _ _
        _ ≤ L_g * ‖u - v‖ := hg_lip u v s
        _ ≤ (L_g + 1) * dist u v := by
            rw [dist_eq_norm]
            exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (L_g + 1) * (ε / (L_g + 1)) := mul_lt_mul_of_pos_left hu (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact (hcont.measurable.comp measurable_fst).indicator
      (measurable_snd (measurableSet_singleton s))
  have hxm (j : ℕ) : Measurable (x j) := markovianSA_measurable hg_m (fun _ ↦ η₀) x₀ j
  have hxm_pi (j : ℕ) : StronglyMeasurable[Filtration.piLE j] (x j) := by
    have heq : x j = fun ω ↦ markovianSAHist g (fun _ ↦ η₀) x₀ j (frestrictLe j ω) := by
      ext ω; exact markovianSA_eq_hist g (fun _ ↦ η₀) x₀ j ω
    rw [heq, Filtration.piLE_eq_comap_frestrictLe]
    exact ((markovianSAHist_measurable hg_m (fun _ ↦ η₀) x₀ j).stronglyMeasurable).comp_measurable
      (measurable_iff_comap_le.mpr le_rfl)
  have hq_nn : ∀ s, 0 ≤ q s := fun s ↦ hq.1.1 s
  have hq_sum : ∑ s : S, q s = 1 := hq.1.2
  have hq_le1 : ∀ s, |q s| ≤ 1 := fun s ↦ by
    have h1 := Finset.single_le_sum (f := q) (fun t _ ↦ hq_nn t) (Finset.mem_univ s)
    rw [hq_sum] at h1
    rwa [abs_of_nonneg (hq_nn s)]
  have hF_lip : ∀ u v, ‖F u - F v‖ ≤ L_g * ‖u - v‖ := by
    intro u v; dsimp [F]; rw [← Finset.sum_sub_distrib]
    calc ‖∑ s : S, (q s • g u s - q s • g v s)‖
        ≤ ∑ s : S, ‖q s • (g u s - g v s)‖ := by
          simpa only [smul_sub] using norm_sum_le Finset.univ (fun s ↦ q s • g u s - q s • g v s)
      _ = ∑ s : S, q s * ‖g u s - g v s‖ := Finset.sum_congr rfl fun s _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hq_nn s)]
      _ ≤ ∑ s : S, q s * (L_g * ‖u - v‖) := Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (hg_lip u v s) (hq_nn s)
      _ = L_g * ‖u - v‖ := by rw [← Finset.sum_mul, hq_sum, one_mul]
  have hF_bound : ∀ v, ‖F v‖ ≤ L_g * ‖v - xStar‖ + σ_g := by
    intro v; dsimp [F]
    calc ‖∑ s : S, q s • g v s‖ ≤ ∑ s : S, ‖q s • g v s‖ := norm_sum_le _ _
      _ = ∑ s : S, q s * ‖g v s‖ := Finset.sum_congr rfl fun s _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hq_nn s)]
      _ ≤ ∑ s : S, q s * (L_g * ‖v - xStar‖ + σ_g) := Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (hg_bound v s) (hq_nn s)
      _ = L_g * ‖v - xStar‖ + σ_g := by rw [← Finset.sum_mul, hq_sum, one_mul]
  have hdist_int (j : ℕ) : Integrable (fun ω ↦ ‖x j ω - xStar‖ ^ 2) ν :=
    markovianSA_integrable_dist_sq K μ hg_m hL_g hσ_g hg_bound hη_nn x₀ j
  have hl1_err : ∀ s₀ : S, FiniteProbability.l1Distance
      ((fun p ↦ FiniteProbability.mix p Krow)^[τ] (Pi.single s₀ 1)) q ≤ 2 * (1 - δ) ^ τ := by
    intro s₀
    have hs0_simplex : (Pi.single s₀ (1 : ℝ)) ∈ simplex S := by
      refine ⟨fun t ↦ ?_, by simp⟩
      by_cases h : t = s₀ <;> simp [h]
    have hl1 := FiniteProbability.markovChain_l1_error_le hK_s hν hδ1 hminor hs0_simplex hq τ
    have h2 := FiniteProbability.l1Distance_le_two hs0_simplex hq.1
    exact hl1.trans ((mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.mpr hδ1) τ)).trans_eq
      (mul_comm _ 2))
  have hrec :
      (∫ ω, ‖x (τ + (j + 1)) ω - xStar‖ ^ 2 ∂ν) ≤
        (1 - κ * η₀) * (∫ ω, ‖x (τ + j) ω - xStar‖ ^ 2 ∂ν) + R_mix := by
    obtain ⟨C_j, _, hC_j⟩ := markovianSA_uniform_dist_bound hL_g hσ_g hg_bound hη_nn x₀ j
    obtain ⟨C_tj, _, hC_tj⟩ := markovianSA_uniform_dist_bound hL_g hσ_g hg_bound hη_nn x₀ (τ + j)
    let d_lag (ω : ℕ → S) : ℝ := ‖x j ω - xStar‖
    let d_cur (ω : ℕ → S) : ℝ := ‖x (τ + j) ω - xStar‖
    have hlag_ω : ∀ ω, ‖x (τ + j) ω - x j ω‖ ≤
        2 * (τ : ℝ) * η₀ * (L_g * d_lag ω + σ_g) := by
      intro ω; rw [Nat.add_comm τ j]
      exact finite_markovianSA_lag_bound hL_g hσ_g hη₀.le hg_bound x₀ j τ (by linarith) ω
    have hdlag_le : ∀ ω, d_lag ω ≤ 2 * d_cur ω + 4 * (τ : ℝ) * η₀ * σ_g := by
      intro ω
      have htri : d_lag ω ≤ d_cur ω + ‖x (τ + j) ω - x j ω‖ := by
        dsimp [d_lag, d_cur]
        calc ‖x j ω - xStar‖ = ‖(x (τ + j) ω - xStar) - (x (τ + j) ω - x j ω)‖ := by abel_nf
          _ ≤ ‖x (τ + j) ω - xStar‖ + ‖x (τ + j) ω - x j ω‖ := norm_sub_le _ _
      have h1 : d_lag ω ≤ d_cur ω + 2 * (τ : ℝ) * η₀ * L_g * d_lag ω + 2 * (τ : ℝ) * η₀ * σ_g := by
        linarith [hlag_ω ω]
      have h2 : 2 * (τ : ℝ) * η₀ * L_g ≤ 1 / 2 := by linarith
      nlinarith [norm_nonneg (x j ω - xStar)]
    have h_mix_sum_int : Integrable (fun ω ↦ ∑ s : S, ⟪g (x j ω) s, x j ω - xStar⟫_ℝ *
        (((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) (ω j)) - q s)) ν := by
      refine integrable_finsetSum _ fun s _ ↦ ?_
      have hm1 : Measurable (fun ω ↦ ⟪g (x j ω) s, x j ω - xStar⟫_ℝ) :=
        measurable_inner (hg_m.comp ((hxm j).prodMk measurable_const))
          ((hxm j).sub measurable_const)
      have hmK : Measurable ((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ)))) :=
        Measurable.of_discrete
      refine Integrable.of_bound ((hm1.stronglyMeasurable.mul
        ((hmK.comp (measurable_pi_apply j)).sub
          measurable_const).stronglyMeasurable)).aestronglyMeasurable
        ((L_g * C_j + σ_g) * C_j * 2) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hbnd : ∀ t u, |(markovOperator K)^[t] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) u| ≤ 1 := by
        intro t; induction t with
        | zero =>
          intro u; by_cases h : u = s <;> simp [h]
        | succ t iht =>
          intro u; rw [Function.iterate_succ_apply']
          exact markovOperator_norm_le K 1 (fun v ↦ by simpa [Real.norm_eq_abs] using iht v) u
      have ha1 : |⟪g (x j ω) s, x j ω - xStar⟫_ℝ| ≤ (L_g * C_j + σ_g) * C_j :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul ((hg_bound _ _).trans (by
          gcongr; exact hC_j ω)) (hC_j ω) (norm_nonneg _) (by positivity))
      exact mul_le_mul ha1 ((abs_sub _ _).trans (by linarith [hbnd τ (ω j), hq_le1 s]))
        (abs_nonneg _) (by positivity)
    have hmix_int :
        (∫ ω, ⟪g (x j ω) (ω (τ + j)) - F (x j ω), x j ω - xStar⟫_ℝ ∂ν) =
          ∫ ω, ∑ s : S, ⟪g (x j ω) s, x j ω - xStar⟫_ℝ *
            (((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) (ω j)) - q s) ∂ν := by
      have h_split (ω : ℕ → S) :
          ⟪g (x j ω) (ω (τ + j)) - F (x j ω), x j ω - xStar⟫_ℝ =
            ∑ s : S, ⟪g (x j ω) s, x j ω - xStar⟫_ℝ *
              (Set.indicator {s} (fun _ ↦ (1 : ℝ)) (ω (τ + j)) - q s) := by
        have hg_ind : g (x j ω) (ω (τ + j)) =
            ∑ s : S, Set.indicator {s} (fun _ ↦ (1 : ℝ)) (ω (τ + j)) • g (x j ω) s := by
          simp only [Set.indicator_apply, Set.mem_singleton_iff]
          rw [Finset.sum_eq_single (ω (τ + j))]
          · simp
          · intro s _ hs; simp [hs.symm]
          · intro hs; exact False.elim (hs (Finset.mem_univ _))
        rw [inner_sub_left, hg_ind]
        dsimp [F]
        simp only [sum_inner, real_inner_smul_left, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      simp_rw [h_split]
      have hint_term (s : S) : Integrable (fun ω ↦ ⟪g (x j ω) s, x j ω - xStar⟫_ℝ *
          (Set.indicator {s} (fun _ ↦ (1 : ℝ)) (ω (τ + j)) - q s)) ν := by
        have hm1 : Measurable (fun ω ↦ ⟪g (x j ω) s, x j ω - xStar⟫_ℝ) :=
          measurable_inner (hg_m.comp ((hxm j).prodMk measurable_const))
            ((hxm j).sub measurable_const)
        have hm2 : Measurable (fun ω : ℕ → S ↦
            Set.indicator {s} (fun _ ↦ (1 : ℝ)) (ω (τ + j)) - q s) :=
          (Measurable.indicator measurable_const
            ((measurable_pi_apply (τ + j)) (measurableSet_singleton s))).sub measurable_const
        refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable
          ((L_g * C_j + σ_g) * C_j * 2) (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have ha1 : |⟪g (x j ω) s, x j ω - xStar⟫_ℝ| ≤ (L_g * C_j + σ_g) * C_j :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul ((hg_bound _ _).trans (by
            gcongr; exact hC_j ω)) (hC_j ω) (norm_nonneg _) (by positivity))
        have hi1 : |Set.indicator {s} (fun _ ↦ (1 : ℝ)) (ω (τ + j))| ≤ 1 := by
          by_cases h : ω (τ + j) = s <;> simp [h]
        exact mul_le_mul ha1 ((abs_sub _ _).trans (by linarith [hq_le1 s]))
          (abs_nonneg _) (by positivity)
      have hint_rhs (s : S) : Integrable (fun ω ↦ ⟪g (x j ω) s, x j ω - xStar⟫_ℝ *
          (((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) (ω j)) - q s)) ν := by
        have hm1 : Measurable (fun ω ↦ ⟪g (x j ω) s, x j ω - xStar⟫_ℝ) :=
          measurable_inner (hg_m.comp ((hxm j).prodMk measurable_const))
            ((hxm j).sub measurable_const)
        have hmK : Measurable ((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ)))) :=
          Measurable.of_discrete
        refine Integrable.of_bound (hm1.mul
          ((hmK.comp (measurable_pi_apply j)).sub measurable_const)).aestronglyMeasurable
          ((L_g * C_j + σ_g) * C_j * 2) (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have hbnd : ∀ t u,
            |(markovOperator K)^[t] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) u| ≤ 1 := by
          intro t; induction t with
          | zero =>
            intro u; by_cases h : u = s <;> simp [h]
          | succ t iht =>
            intro u; rw [Function.iterate_succ_apply']
            exact markovOperator_norm_le K 1 (fun v ↦ by simpa [Real.norm_eq_abs] using iht v) u
        have ha1 : |⟪g (x j ω) s, x j ω - xStar⟫_ℝ| ≤ (L_g * C_j + σ_g) * C_j :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul ((hg_bound _ _).trans (by
            gcongr; exact hC_j ω)) (hC_j ω) (norm_nonneg _) (by positivity))
        exact mul_le_mul ha1 ((abs_sub _ _).trans (by linarith [hbnd τ (ω j), hq_le1 s]))
          (abs_nonneg _) (by positivity)
      rw [integral_finsetSum _ fun s _ ↦ hint_term s,
        integral_finsetSum _ fun s _ ↦ hint_rhs s]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      let c_s (ω : ℕ → S) : ℝ := ⟪g (x j ω) s, x j ω - xStar⟫_ℝ
      have hc_sm : StronglyMeasurable[Filtration.piLE j] c_s := by
        have hcs_m : StronglyMeasurable[Filtration.piLE j] (fun ω ↦ g (x j ω) s) :=
          ((hg_m.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable).comp_measurable
            (hxm_pi j).measurable
        exact hcs_m.inner ((hxm_pi j).sub stronglyMeasurable_const)
      have hc_b : ∀ ω, |c_s ω| ≤ (L_g * C_j + σ_g) * C_j := fun ω ↦
        (abs_real_inner_le_norm _ _).trans (mul_le_mul ((hg_bound _ _).trans (by
          gcongr; exact hC_j ω)) (hC_j ω) (norm_nonneg _) (by positivity))
      have hind_m : StronglyMeasurable (Set.indicator {s} (fun _ ↦ (1 : ℝ))) :=
        StronglyMeasurable.of_discrete
      have hind_b : ∀ u, ‖Set.indicator {s} (fun _ ↦ (1 : ℝ)) u‖ ≤ (1 : ℝ) := fun u ↦ by
        by_cases h : u = s
        · simp [Set.indicator_of_mem, h]
        · simp [Set.indicator_of_notMem, h]
      have hce_tau := markovTrajectoryMeasure_condExp_add K μ hind_m hind_b j τ
      have hint_ind :
          Integrable (fun ω ↦ c_s ω * Set.indicator {s} (fun _ ↦ (1 : ℝ)) (ω (j + τ))) ν := by
        refine Integrable.of_bound
          (((hc_sm.mono (Filtration.piLE.le j)).mul
            (hind_m.comp_measurable (measurable_pi_apply (j + τ))))).aestronglyMeasurable
          ((L_g * C_j + σ_g) * C_j) (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        calc |c_s ω| * |Set.indicator {s} (fun _ ↦ (1 : ℝ)) (ω (j + τ))|
            ≤ (L_g * C_j + σ_g) * C_j * 1 :=
              mul_le_mul (hc_b ω) (by simpa [Real.norm_eq_abs] using hind_b (ω (j + τ)))
                (abs_nonneg _) (by positivity)
          _ = (L_g * C_j + σ_g) * C_j := mul_one _
      have hint_ind_only :
          Integrable (fun ω ↦ Set.indicator {s} (fun _ ↦ (1 : ℝ)) (ω (j + τ))) ν :=
        Integrable.of_bound
          (hind_m.comp_measurable (measurable_pi_apply (j + τ))).aestronglyMeasurable
          1 (ae_of_all _ fun ω ↦ hind_b (ω (j + τ)))
      have hpull :
          ν[fun ω' ↦ c_s ω' * Set.indicator {s} (fun _ ↦ (1 : ℝ)) (ω' (j + τ)) |
              Filtration.piLE j] =ᵐ[ν]
            fun ω ↦ c_s ω *
              ν[fun ω' ↦ Set.indicator {s} (fun _ ↦ (1 : ℝ)) (ω' (j + τ)) |
                Filtration.piLE j] ω :=
        condExp_mul_of_stronglyMeasurable_left hc_sm
          (g := fun ω ↦ Set.indicator {s} (fun _ ↦ (1 : ℝ)) (ω (j + τ)))
          hint_ind hint_ind_only
      have hleft : ∫ ω, c_s ω * Set.indicator {s} (fun _ ↦ (1 : ℝ)) (ω (τ + j)) ∂ν =
          ∫ ω, c_s ω * ((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) (ω j)) ∂ν := by
        simp_rw [Nat.add_comm τ j]
        have hint_ce : ∫ ω, c_s ω * Set.indicator {s} (fun _ ↦ (1 : ℝ)) (ω (j + τ)) ∂ν =
            ∫ ω, ν[fun ω' ↦ c_s ω' * Set.indicator {s} (fun _ ↦ (1 : ℝ)) (ω' (j + τ)) |
              Filtration.piLE j] ω ∂ν :=
          (integral_condExp (Filtration.piLE.le j)).symm
        rw [hint_ce]
        refine integral_congr_ae ?_
        filter_upwards [hpull, hce_tau] with ω hp hτ_eq
        change ν[fun ω' ↦ c_s ω' * Set.indicator {s} (fun _ ↦ (1 : ℝ)) (ω' (j + τ)) |
            Filtration.piLE j] ω =
          c_s ω * ((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) (ω j))
        rw [hp, hτ_eq]
      have hint_c : Integrable c_s ν := Integrable.of_bound
        (hc_sm.mono (Filtration.piLE.le j)).aestronglyMeasurable ((L_g * C_j + σ_g) * C_j)
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hc_b ω)
      have hint_cK : Integrable (fun ω ↦ c_s ω *
          ((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) (ω j))) ν := by
        have hmK : Measurable ((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ)))) :=
          Measurable.of_discrete
        refine Integrable.of_bound ((hc_sm.mono (Filtration.piLE.le j)).mul
          (hmK.comp (measurable_pi_apply j)).stronglyMeasurable).aestronglyMeasurable
          ((L_g * C_j + σ_g) * C_j) (ae_of_all _ fun ω ↦ ?_)
        have hbnd : ∀ t u,
            |(markovOperator K)^[t] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) u| ≤ 1 := by
          intro t; induction t with
          | zero =>
            intro u; by_cases h : u = s <;> simp [h]
          | succ t iht =>
            intro u; rw [Function.iterate_succ_apply']
            exact markovOperator_norm_le K 1 (fun v ↦ by simpa [Real.norm_eq_abs] using iht v) u
        rw [Real.norm_eq_abs, abs_mul]
        calc |c_s ω| * |(markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) (ω j)|
            ≤ (L_g * C_j + σ_g) * C_j * 1 := mul_le_mul (hc_b ω) (hbnd τ (ω j)) (abs_nonneg _)
              (by positivity)
          _ = (L_g * C_j + σ_g) * C_j := mul_one _
      have hint_ind_c :
          Integrable (fun ω ↦ c_s ω * Set.indicator {s} (fun _ ↦ (1 : ℝ)) (ω (τ + j))) ν := by
        simpa only [Nat.add_comm τ j] using hint_ind
      have hsub_l : (fun ω ↦ c_s ω * (Set.indicator {s} (fun _ ↦ (1 : ℝ)) (ω (τ + j)) - q s)) =
          fun ω ↦ c_s ω * Set.indicator {s} (fun _ ↦ (1 : ℝ)) (ω (τ + j)) - c_s ω * q s := by
        ext ω; ring
      have hsub_r : (fun ω ↦ c_s ω *
          (((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) (ω j)) - q s)) =
          fun ω ↦ c_s ω * ((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) (ω j)) -
            c_s ω * q s := by
        ext ω; ring
      rw [hsub_l, hsub_r, integral_sub hint_ind_c (hint_c.mul_const _),
        integral_sub hint_cK (hint_c.mul_const _), hleft]
    have h_mix_rhs_int : Integrable
        (fun ω ↦ 2 * η₀ * (2 * (1 - δ) ^ τ * (L_g * d_lag ω + σ_g) * d_lag ω)) ν := by
      have hm_lag : Measurable d_lag := ((hxm j).sub measurable_const).norm
      refine (Integrable.of_bound
        ((((hm_lag.const_mul L_g |>.add measurable_const).const_mul (2 * (1 - δ) ^ τ)).mul
          hm_lag).const_mul (2 * η₀)).aestronglyMeasurable
        (2 * η₀ * (2 * (1 - δ) ^ τ * (L_g * C_j + σ_g) * C_j)) (ae_of_all _ fun ω ↦ ?_))
      have hd := hC_j ω
      have h_delta : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
      have hdl_nn : 0 ≤ d_lag ω := norm_nonneg _
      have hC_nn : 0 ≤ C_j := le_trans hdl_nn hd
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))
          hd hdl_nn (by positivity))
        (by positivity)
    have hmix_bound :
        -(2 * η₀ * ∫ ω, ⟪g (x j ω) (ω (τ + j)) - F (x j ω), x j ω - xStar⟫_ℝ ∂ν) ≤
          ∫ ω, 2 * η₀ * (2 * (1 - δ) ^ τ * (L_g * d_lag ω + σ_g) * d_lag ω) ∂ν := by
      rw [hmix_int, ← integral_const_mul, ← integral_neg]
      refine integral_mono (h_mix_sum_int.const_mul (2 * η₀)).neg h_mix_rhs_int fun ω ↦ ?_
      have hpt : -(∑ s : S, ⟪g (x j ω) s, x j ω - xStar⟫_ℝ *
          (((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) (ω j)) - q s)) ≤
          2 * (1 - δ) ^ τ * (L_g * d_lag ω + σ_g) * d_lag ω := by
        have hl1 := hl1_err (ω j)
        have hl1_eq : FiniteProbability.l1Distance
            ((fun p ↦ FiniteProbability.mix p Krow)^[τ] (Pi.single (ω j) 1)) q =
            ∑ s : S,
              |((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) (ω j)) - q s| := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hind := iterate_markovOperator_indicator_eq_mix K (Pi.single (ω j) (1 : ℝ)) s τ
          let p₀ : S → ℝ := Pi.single (ω j) (1 : ℝ)
          have hsingle : (∑ s₀ : S, p₀ s₀ *
              ((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) s₀)) =
              (markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) (ω j) := by
            rw [Finset.sum_eq_single (ω j)]
            · simp [p₀]
            · intro t _ ht; simp [p₀, Pi.single_eq_of_ne ht]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          dsimp only [Krow]
          rw [← hind, hsingle]
        rw [hl1_eq] at hl1
        calc -(∑ s : S, ⟪g (x j ω) s, x j ω - xStar⟫_ℝ *
              (((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) (ω j)) - q s))
            ≤ ∑ s : S, |⟪g (x j ω) s, x j ω - xStar⟫_ℝ| *
                |((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) (ω j)) - q s| :=
              (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun s _ ↦ (abs_mul _ _).le))
          _ ≤ ∑ s : S, ((L_g * d_lag ω + σ_g) * d_lag ω) *
                |((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) (ω j)) - q s| :=
              Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right
                ((abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_right (hg_bound _ _) (norm_nonneg _))) (abs_nonneg _)
          _ = (L_g * d_lag ω + σ_g) * d_lag ω *
                ∑ s : S,
                  |((markovOperator K)^[τ] (Set.indicator {s} (fun _ ↦ (1 : ℝ))) (ω j)) - q s| :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (L_g * d_lag ω + σ_g) * d_lag ω * (2 * (1 - δ) ^ τ) :=
              mul_le_mul_of_nonneg_left hl1
                (mul_nonneg (add_nonneg (mul_nonneg hL_g (norm_nonneg _)) hσ_g) (norm_nonneg _))
          _ = 2 * (1 - δ) ^ τ * (L_g * d_lag ω + σ_g) * d_lag ω := by ring
      nlinarith [hη₀.le]
    have hpt_main : ∀ ω, ‖x (τ + (j + 1)) ω - xStar‖ ^ 2 ≤
        (1 - 2 * κ * η₀ + 2 * η₀ ^ 2 * L_g ^ 2) * d_cur ω ^ 2 + 2 * η₀ ^ 2 * σ_g ^ 2 +
          2 * η₀ * (2 * L_g * (2 * (τ : ℝ) * η₀ * (L_g * d_lag ω + σ_g)) * d_cur ω +
            2 * (L_g * d_lag ω + σ_g) * (2 * (τ : ℝ) * η₀ * (L_g * d_lag ω + σ_g))) -
          2 * η₀ * ⟪g (x j ω) (ω (τ + j)) - F (x j ω), x j ω - xStar⟫_ℝ := by
      intro ω
      have hsucc : x (τ + (j + 1)) ω - xStar =
          (x (τ + j) ω - xStar) - η₀ • g (x (τ + j) ω) (ω (τ + j)) := by
        dsimp only [x]
        rw [show τ + (j + 1) = (τ + j) + 1 by omega, markovianSA_succ, sub_right_comm]
      rw [hsucc, norm_sub_sq_real, real_inner_smul_right, real_inner_comm]
      have hg_sq : ‖η₀ • g (x (τ + j) ω) (ω (τ + j))‖ ^ 2 ≤
          2 * η₀ ^ 2 * L_g ^ 2 * d_cur ω ^ 2 + 2 * η₀ ^ 2 * σ_g ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hη₀.le, mul_pow]
        have hg_sq1 : ‖g (x (τ + j) ω) (ω (τ + j))‖ ^ 2 ≤ (L_g * d_cur ω + σ_g) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hg_bound _ _) 2
        have hg_sq2 : (L_g * d_cur ω + σ_g) ^ 2 ≤ 2 * (L_g * d_cur ω) ^ 2 + 2 * σ_g ^ 2 := by
          nlinarith [sq_nonneg (L_g * d_cur ω - σ_g)]
        calc η₀ ^ 2 * ‖g (x (τ + j) ω) (ω (τ + j))‖ ^ 2
            ≤ η₀ ^ 2 * (2 * (L_g * d_cur ω) ^ 2 + 2 * σ_g ^ 2) :=
              mul_le_mul_of_nonneg_left (hg_sq1.trans hg_sq2) (sq_nonneg _)
          _ = 2 * η₀ ^ 2 * L_g ^ 2 * d_cur ω ^ 2 + 2 * η₀ ^ 2 * σ_g ^ 2 := by ring
      have hsplit : ⟪g (x (τ + j) ω) (ω (τ + j)), x (τ + j) ω - xStar⟫_ℝ =
          ⟪F (x (τ + j) ω), x (τ + j) ω - xStar⟫_ℝ +
          ⟪g (x (τ + j) ω) (ω (τ + j)) - g (x j ω) (ω (τ + j)), x (τ + j) ω - xStar⟫_ℝ +
          ⟪F (x j ω) - F (x (τ + j) ω), x (τ + j) ω - xStar⟫_ℝ +
          ⟪g (x j ω) (ω (τ + j)) - F (x j ω), (x (τ + j) ω - xStar) - (x j ω - xStar)⟫_ℝ +
          ⟪g (x j ω) (ω (τ + j)) - F (x j ω), x j ω - xStar⟫_ℝ := by
        have ha := inner_sub_left (𝕜 := ℝ) (g (x (τ + j) ω) (ω (τ + j)))
          (g (x j ω) (ω (τ + j))) (x (τ + j) ω - xStar)
        have hb := inner_sub_left (𝕜 := ℝ) (F (x j ω)) (F (x (τ + j) ω)) (x (τ + j) ω - xStar)
        have hc := inner_sub_right (𝕜 := ℝ) (g (x j ω) (ω (τ + j)) - F (x j ω))
          (x (τ + j) ω - xStar) (x j ω - xStar)
        have hd := inner_sub_left (𝕜 := ℝ) (g (x j ω) (ω (τ + j))) (F (x j ω))
          (x (τ + j) ω - xStar)
        linarith
      have hF_m := hmono (x (τ + j) ω)
      have hb1 : -⟪g (x (τ + j) ω) (ω (τ + j)) - g (x j ω) (ω (τ + j)), x (τ + j) ω - xStar⟫_ℝ ≤
          L_g * ‖x (τ + j) ω - x j ω‖ * d_cur ω :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hg_lip _ _ _) (norm_nonneg _)))
      have hb2 : -⟪F (x j ω) - F (x (τ + j) ω), x (τ + j) ω - xStar⟫_ℝ ≤
          L_g * ‖x (τ + j) ω - x j ω‖ * d_cur ω := by
        have hlip := hF_lip (x j ω) (x (τ + j) ω)
        rw [norm_sub_rev (x j ω) (x (τ + j) ω)] at hlip
        exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hlip (norm_nonneg _)))
      have hb3 : -⟪g (x j ω) (ω (τ + j)) - F (x j ω), (x (τ + j) ω - xStar) - (x j ω - xStar)⟫_ℝ ≤
          2 * (L_g * d_lag ω + σ_g) * ‖x (τ + j) ω - x j ω‖ := by
        refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
        rw [show (x (τ + j) ω - xStar) - (x j ω - xStar) = x (τ + j) ω - x j ω by abel]
        have hgn : ‖g (x j ω) (ω (τ + j)) - F (x j ω)‖ ≤ 2 * (L_g * d_lag ω + σ_g) := by
          calc ‖g (x j ω) (ω (τ + j)) - F (x j ω)‖
              ≤ ‖g (x j ω) (ω (τ + j))‖ + ‖F (x j ω)‖ := norm_sub_le _ _
            _ ≤ (L_g * d_lag ω + σ_g) + (L_g * d_lag ω + σ_g) :=
                add_le_add (hg_bound _ _) (hF_bound _)
            _ = 2 * (L_g * d_lag ω + σ_g) := by ring
        exact mul_le_mul_of_nonneg_right hgn (norm_nonneg _)
      have hlag_w := hlag_ω ω
      have hb1' : L_g * ‖x (τ + j) ω - x j ω‖ * d_cur ω ≤
          L_g * (2 * (τ : ℝ) * η₀ * (L_g * d_lag ω + σ_g)) * d_cur ω :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlag_w hL_g) (norm_nonneg _)
      have hb3' : 2 * (L_g * d_lag ω + σ_g) * ‖x (τ + j) ω - x j ω‖ ≤
          2 * (L_g * d_lag ω + σ_g) * (2 * (τ : ℝ) * η₀ * (L_g * d_lag ω + σ_g)) :=
        mul_le_mul_of_nonneg_left hlag_w
          (mul_nonneg zero_le_two (add_nonneg (mul_nonneg hL_g (norm_nonneg _)) hσ_g))
      rw [hsplit]
      nlinarith [hη₀.le, hF_m, hg_sq, hb1, hb2, hb3, hb1', hb3']
    have hpt_quad : ∀ ω,
        (1 - 2 * κ * η₀ + 2 * η₀ ^ 2 * L_g ^ 2) * d_cur ω ^ 2 + 2 * η₀ ^ 2 * σ_g ^ 2 +
          2 * η₀ * (2 * L_g * (2 * (τ : ℝ) * η₀ * (L_g * d_lag ω + σ_g)) * d_cur ω +
            2 * (L_g * d_lag ω + σ_g) * (2 * (τ : ℝ) * η₀ * (L_g * d_lag ω + σ_g))) +
          2 * η₀ * (2 * (1 - δ) ^ τ * (L_g * d_lag ω + σ_g) * d_lag ω) ≤
        (1 - κ * η₀) * d_cur ω ^ 2 + R_mix := fun ω ↦
      doeblin_quad_scalar hκ hη₀ hL_g hσ_g hδ1 (norm_nonneg _) (norm_nonneg _) hlag
        (by linarith [hstep, hmix]) (hdlag_le ω) (by dsimp [B_lin]; ring) rfl
    have h_inner_int :
        Integrable (fun ω ↦ ⟪g (x j ω) (ω (τ + j)) - F (x j ω), x j ω - xStar⟫_ℝ) ν := by
      have hm1 : Measurable (fun ω ↦ g (x j ω) (ω (τ + j)) - F (x j ω)) := by
        have hmF : Measurable (fun ω ↦ F (x j ω)) :=
          Finset.measurable_sum Finset.univ fun s _ ↦
            (hg_m.comp ((hxm j).prodMk measurable_const)).const_smul (q s)
        exact (hg_m.comp ((hxm j).prodMk (measurable_pi_apply (τ + j)))).sub hmF
      refine Integrable.of_bound
        (measurable_inner hm1 ((hxm j).sub measurable_const)).aestronglyMeasurable
        (2 * (L_g * C_j + σ_g) * C_j) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans
        (mul_le_mul ?_ (hC_j ω) (norm_nonneg _) (by positivity))
      have h1 : L_g * ‖x j ω - xStar‖ + σ_g ≤ L_g * C_j + σ_g :=
        add_le_add (mul_le_mul_of_nonneg_left (hC_j ω) hL_g) le_rfl
      calc ‖g (x j ω) (ω (τ + j)) - F (x j ω)‖ ≤ ‖g (x j ω) (ω (τ + j))‖ + ‖F (x j ω)‖ :=
            norm_sub_le _ _
        _ ≤ (L_g * ‖x j ω - xStar‖ + σ_g) + (L_g * ‖x j ω - xStar‖ + σ_g) :=
            add_le_add (hg_bound _ _) (hF_bound _)
        _ ≤ 2 * (L_g * C_j + σ_g) := by linarith
    have h_tau_int : Integrable (fun ω ↦ 2 * η₀ * (2 * L_g * (2 * (τ : ℝ) * η₀ *
        (L_g * d_lag ω + σ_g)) * d_cur ω +
        2 * (L_g * d_lag ω + σ_g) * (2 * (τ : ℝ) * η₀ * (L_g * d_lag ω + σ_g)))) ν := by
      have hm_lag : Measurable d_lag := ((hxm j).sub measurable_const).norm
      have hm_cur : Measurable d_cur := ((hxm (τ + j)).sub measurable_const).norm
      have hm_lin : Measurable (fun ω ↦ L_g * d_lag ω + σ_g) :=
        (hm_lag.const_mul L_g).add measurable_const
      have hm_p1 : Measurable
          (fun ω ↦ 2 * L_g * (2 * (τ : ℝ) * η₀ * (L_g * d_lag ω + σ_g)) * d_cur ω) :=
        ((hm_lin.const_mul (2 * (τ : ℝ) * η₀)).const_mul (2 * L_g)).mul hm_cur
      have hm_p2 : Measurable
          (fun ω ↦ 2 * (L_g * d_lag ω + σ_g) * (2 * (τ : ℝ) * η₀ * (L_g * d_lag ω + σ_g))) :=
        (hm_lin.const_mul 2).mul (hm_lin.const_mul (2 * (τ : ℝ) * η₀))
      have hm_all : Measurable (fun ω ↦ 2 * η₀ * (2 * L_g * (2 * (τ : ℝ) * η₀ *
          (L_g * d_lag ω + σ_g)) * d_cur ω +
          2 * (L_g * d_lag ω + σ_g) * (2 * (τ : ℝ) * η₀ * (L_g * d_lag ω + σ_g)))) :=
        (hm_p1.add hm_p2).const_mul (2 * η₀)
      let B_tau : ℝ := 2 * η₀ * (2 * L_g * (2 * (τ : ℝ) * η₀ * (L_g * C_j + σ_g)) * C_tj +
        2 * (L_g * C_j + σ_g) * (2 * (τ : ℝ) * η₀ * (L_g * C_j + σ_g)))
      refine Integrable.of_bound hm_all.aestronglyMeasurable B_tau (ae_of_all _ fun ω ↦ ?_)
      have h1 : d_lag ω ≤ C_j := hC_j ω
      have h2 : d_cur ω ≤ C_tj := hC_tj ω
      have hd1_nn : 0 ≤ d_lag ω := norm_nonneg _
      have hd2_nn : 0 ≤ d_cur ω := norm_nonneg _
      have hL1 : L_g * d_lag ω + σ_g ≤ L_g * C_j + σ_g :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hL_g) le_rfl
      have hL1_nn : 0 ≤ L_g * d_lag ω + σ_g := add_nonneg (mul_nonneg hL_g hd1_nn) hσ_g
      have h2τη_nn : 0 ≤ 2 * (τ : ℝ) * η₀ := by positivity
      have h2Lg_nn : 0 ≤ 2 * L_g := by positivity
      have h2η_nn : 0 ≤ 2 * η₀ := by positivity
      have ha : 2 * L_g * (2 * (τ : ℝ) * η₀ * (L_g * d_lag ω + σ_g)) * d_cur ω ≤
          2 * L_g * (2 * (τ : ℝ) * η₀ * (L_g * C_j + σ_g)) * C_tj :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hL1 h2τη_nn) h2Lg_nn) h2 hd2_nn
          (mul_nonneg h2Lg_nn
            (mul_nonneg h2τη_nn (add_nonneg (mul_nonneg hL_g (le_trans hd1_nn h1)) hσ_g)))
      have hb : 2 * (L_g * d_lag ω + σ_g) * (2 * (τ : ℝ) * η₀ * (L_g * d_lag ω + σ_g)) ≤
          2 * (L_g * C_j + σ_g) * (2 * (τ : ℝ) * η₀ * (L_g * C_j + σ_g)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hL1 zero_le_two)
          (mul_le_mul_of_nonneg_left hL1 h2τη_nn) (mul_nonneg h2τη_nn hL1_nn)
          (mul_nonneg zero_le_two (add_nonneg (mul_nonneg hL_g (le_trans hd1_nn h1)) hσ_g))
      have hval_nn : 0 ≤ 2 * η₀ * (2 * L_g * (2 * (τ : ℝ) * η₀ *
          (L_g * d_lag ω + σ_g)) * d_cur ω +
          2 * (L_g * d_lag ω + σ_g) * (2 * (τ : ℝ) * η₀ * (L_g * d_lag ω + σ_g))) :=
        mul_nonneg h2η_nn (add_nonneg
          (mul_nonneg (mul_nonneg h2Lg_nn (mul_nonneg h2τη_nn hL1_nn)) hd2_nn)
          (mul_nonneg (mul_nonneg zero_le_two hL1_nn) (mul_nonneg h2τη_nn hL1_nn)))
      rw [Real.norm_of_nonneg hval_nn]
      exact mul_le_mul_of_nonneg_left (add_le_add ha hb) h2η_nn
    let f_a : (ℕ → S) → ℝ := fun ω ↦ (1 - 2 * κ * η₀ + 2 * η₀ ^ 2 * L_g ^ 2) * d_cur ω ^ 2
    let f_b : (ℕ → S) → ℝ := fun _ ↦ 2 * η₀ ^ 2 * σ_g ^ 2
    let f_tau : (ℕ → S) → ℝ := fun ω ↦
      2 * η₀ * (2 * L_g * (2 * (τ : ℝ) * η₀ * (L_g * d_lag ω + σ_g)) * d_cur ω +
        2 * (L_g * d_lag ω + σ_g) * (2 * (τ : ℝ) * η₀ * (L_g * d_lag ω + σ_g)))
    let f_inn : (ℕ → S) → ℝ :=
      fun ω ↦ 2 * η₀ * ⟪g (x j ω) (ω (τ + j)) - F (x j ω), x j ω - xStar⟫_ℝ
    let f_mix : (ℕ → S) → ℝ :=
      fun ω ↦ 2 * η₀ * (2 * (1 - δ) ^ τ * (L_g * d_lag ω + σ_g) * d_lag ω)
    have h_a_int : Integrable f_a ν := (hdist_int (τ + j)).const_mul _
    have h_b_int : Integrable f_b ν := integrable_const _
    have h_ab_int : Integrable (fun ω ↦ f_a ω + f_b ω) ν := h_a_int.add h_b_int
    have h_tau_int' : Integrable f_tau ν := h_tau_int
    have h_abt_int : Integrable (fun ω ↦ f_a ω + f_b ω + f_tau ω) ν := h_ab_int.add h_tau_int'
    have h_inn_int : Integrable f_inn ν := h_inner_int.const_mul (2 * η₀)
    have h_mix_int' : Integrable f_mix ν := h_mix_rhs_int
    have h_lhs_main : (∫ ω, ‖x (τ + (j + 1)) ω - xStar‖ ^ 2 ∂ν) ≤
        (1 - 2 * κ * η₀ + 2 * η₀ ^ 2 * L_g ^ 2) * (∫ ω, d_cur ω ^ 2 ∂ν) + 2 * η₀ ^ 2 * σ_g ^ 2 +
          (∫ ω, f_tau ω ∂ν) -
          2 * η₀ * (∫ ω, ⟪g (x j ω) (ω (τ + j)) - F (x j ω), x j ω - xStar⟫_ℝ ∂ν) := by
      have hm1 : (∫ ω, ‖x (τ + (j + 1)) ω - xStar‖ ^ 2 ∂ν) ≤
          ∫ ω, ((f_a ω + f_b ω + f_tau ω) - f_inn ω) ∂ν :=
        integral_mono (hdist_int (τ + (j + 1))) (h_abt_int.sub h_inn_int) hpt_main
      have hs1 : ∫ ω, ((f_a ω + f_b ω + f_tau ω) - f_inn ω) ∂ν =
          (∫ ω, (f_a ω + f_b ω + f_tau ω) ∂ν) - (∫ ω, f_inn ω ∂ν) :=
        integral_sub h_abt_int h_inn_int
      have hs2 : ∫ ω, (f_a ω + f_b ω + f_tau ω) ∂ν =
          (∫ ω, (f_a ω + f_b ω) ∂ν) + (∫ ω, f_tau ω ∂ν) :=
        integral_add h_ab_int h_tau_int'
      have hs3 : ∫ ω, (f_a ω + f_b ω) ∂ν = (∫ ω, f_a ω ∂ν) + (∫ ω, f_b ω ∂ν) :=
        integral_add h_a_int h_b_int
      have ha_eq : ∫ ω, f_a ω ∂ν =
          (1 - 2 * κ * η₀ + 2 * η₀ ^ 2 * L_g ^ 2) * (∫ ω, d_cur ω ^ 2 ∂ν) :=
        integral_const_mul _ _
      have hb_eq : ∫ ω, f_b ω ∂ν = 2 * η₀ ^ 2 * σ_g ^ 2 := by simp [f_b]
      have hinn_eq : ∫ ω, f_inn ω ∂ν =
          2 * η₀ * (∫ ω, ⟪g (x j ω) (ω (τ + j)) - F (x j ω), x j ω - xStar⟫_ℝ ∂ν) :=
        integral_const_mul _ _
      linarith
    have h_int_quad :
        (1 - 2 * κ * η₀ + 2 * η₀ ^ 2 * L_g ^ 2) * (∫ ω, d_cur ω ^ 2 ∂ν) + 2 * η₀ ^ 2 * σ_g ^ 2 +
          (∫ ω, f_tau ω ∂ν) + (∫ ω, f_mix ω ∂ν) ≤
        (1 - κ * η₀) * (∫ ω, d_cur ω ^ 2 ∂ν) + R_mix := by
      let f_rhs : (ℕ → S) → ℝ := fun ω ↦ (1 - κ * η₀) * d_cur ω ^ 2
      have h_rhs1 : Integrable f_rhs ν := (hdist_int (τ + j)).const_mul (1 - κ * η₀)
      have hm2 : ∫ ω, ((f_a ω + f_b ω + f_tau ω) + f_mix ω) ∂ν ≤
          ∫ ω, (f_rhs ω + R_mix) ∂ν :=
        integral_mono (h_abt_int.add h_mix_int') (h_rhs1.add (integrable_const R_mix)) hpt_quad
      have hq1 : ∫ ω, ((f_a ω + f_b ω + f_tau ω) + f_mix ω) ∂ν =
          (∫ ω, (f_a ω + f_b ω + f_tau ω) ∂ν) + (∫ ω, f_mix ω ∂ν) :=
        integral_add h_abt_int h_mix_int'
      have hq2 : ∫ ω, (f_a ω + f_b ω + f_tau ω) ∂ν =
          (∫ ω, (f_a ω + f_b ω) ∂ν) + (∫ ω, f_tau ω ∂ν) :=
        integral_add h_ab_int h_tau_int'
      have hq3 : ∫ ω, (f_a ω + f_b ω) ∂ν = (∫ ω, f_a ω ∂ν) + (∫ ω, f_b ω ∂ν) :=
        integral_add h_a_int h_b_int
      have hq4 : ∫ ω, (f_rhs ω + R_mix) ∂ν = (∫ ω, f_rhs ω ∂ν) + ∫ _ : ℕ → S, R_mix ∂ν :=
        integral_add h_rhs1 (integrable_const R_mix)
      have ha_eq : ∫ ω, f_a ω ∂ν =
          (1 - 2 * κ * η₀ + 2 * η₀ ^ 2 * L_g ^ 2) * (∫ ω, d_cur ω ^ 2 ∂ν) :=
        integral_const_mul _ _
      have hb_eq : ∫ ω, f_b ω ∂ν = 2 * η₀ ^ 2 * σ_g ^ 2 := by simp [f_b]
      have hrhs_eq : ∫ ω, f_rhs ω ∂ν = (1 - κ * η₀) * (∫ ω, d_cur ω ^ 2 ∂ν) :=
        integral_const_mul _ _
      have hR_int_eq : ∫ _ : ℕ → S, R_mix ∂ν = R_mix := by simp
      linarith
    have hmix_bound' :
        -(2 * η₀ * ∫ ω, ⟪g (x j ω) (ω (τ + j)) - F (x j ω), x j ω - xStar⟫_ℝ ∂ν) ≤
          ∫ ω, f_mix ω ∂ν := hmix_bound
    linarith [h_lhs_main, hmix_bound', h_int_quad]
  exact hrec

/-- **Finite-state constant-step Markovian SA under uniform Doeblin minorization.** On a finite
state space `S` whose transition kernel `K` satisfies Doeblin minorization
`δ * ν_dist t ≤ (K s).real {t}` (`0 < δ ≤ 1`) with invariant distribution `q` and stationary drift
`F v = ∑ s, q s • g v s`, choosing a mixing lag `τ : ℕ` so that the geometric mixing error
`2 (1 - δ)^τ` and lag error `τ η₀` are small compared to the coercivity modulus `κ` yields a
finite-time mean-square bound `E[‖x (τ + k) - xStar‖²] ≤ (1 - κ η₀)^k E[‖x τ - xStar‖²] + O(η₀ τ)`
for all `k`. This differs from [srikant2019] by deriving the geometric mixing rate directly from
`FiniteProbability.markovChain_l1_error_le` on `markovTrajectoryMeasure K μ`. -/
@[main_result, cite srikant2019 "Section 3, mixing-time Markovian SA" (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := lastIterate)
    (rate := "Geometric decay after mixing lag τ plus O(τ η₀) floor")]
theorem markovian_sa_finite_doeblin_const_step_mean_square_le
    {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K] (μ : Measure S) [IsProbabilityMeasure μ]
    {ν_dist q : S → ℝ} {δ : ℝ}
    (hK_s : ∀ s, (fun t ↦ (K s).real {t}) ∈ simplex S)
    (hν : ν_dist ∈ simplex S)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hminor : ∀ s t, δ * ν_dist t ≤ (K s).real {t})
    (hq : FiniteProbability.IsInvariant (fun s t ↦ (K s).real {t}) q)
    {g : E → S → E} {xStar : E} {κ L_g σ_g η₀ : ℝ}
    (hκ : 0 < κ) (hL_g : 0 ≤ L_g) (hσ_g : 0 ≤ σ_g) (hη₀ : 0 < η₀)
    (hmono : ∀ v, κ * ‖v - xStar‖ ^ 2 ≤ ⟪∑ s : S, q s • g v s, v - xStar⟫_ℝ)
    (hg_bound : ∀ v s, ‖g v s‖ ≤ L_g * ‖v - xStar‖ + σ_g)
    (hg_lip : ∀ u v s, ‖g u s - g v s‖ ≤ L_g * ‖u - v‖)
    (τ : ℕ)
    (hlag : 4 * (τ : ℝ) * η₀ * L_g ≤ 1)
    (hmix : 16 * (1 - δ) ^ τ * L_g ≤ κ / 4)
    (hstep : 2 * η₀ * L_g ^ 2 + 48 * (τ : ℝ) * η₀ * L_g ^ 2 ≤ κ / 4)
    (hstep_κ : η₀ * κ ≤ 1)
    (x₀ : E) (k : ℕ) :
    let ν := markovTrajectoryMeasure K μ
    let x := markovianSA g (fun _ ↦ η₀) x₀
    let B_lin : ℝ := 80 * (τ : ℝ) * η₀ ^ 2 * L_g * σ_g +
      8 * η₀ * (1 - δ) ^ τ * (16 * (τ : ℝ) * η₀ * L_g * σ_g + 2 * σ_g)
    let R_mix : ℝ := 2 * η₀ ^ 2 * σ_g ^ 2 +
      32 * (τ : ℝ) * η₀ ^ 2 * σ_g ^ 2 +
      4 * η₀ * (1 - δ) ^ τ * (16 * (τ : ℝ) * η₀ * σ_g + 4 * σ_g) * (4 * (τ : ℝ) * η₀ * σ_g) +
      B_lin ^ 2 / (κ * η₀)
    (∫ ω, ‖x (τ + k) ω - xStar‖ ^ 2 ∂ν) ≤
      (1 - κ * η₀) ^ k * (∫ ω, ‖x τ ω - xStar‖ ^ 2 ∂ν) + R_mix / (κ * η₀) := by
  let ν := markovTrajectoryMeasure K μ
  let x := markovianSA g (fun _ ↦ η₀) x₀
  let B_lin : ℝ := 80 * (τ : ℝ) * η₀ ^ 2 * L_g * σ_g +
    8 * η₀ * (1 - δ) ^ τ * (16 * (τ : ℝ) * η₀ * L_g * σ_g + 2 * σ_g)
  let R_mix : ℝ := 2 * η₀ ^ 2 * σ_g ^ 2 +
    32 * (τ : ℝ) * η₀ ^ 2 * σ_g ^ 2 +
    4 * η₀ * (1 - δ) ^ τ * (16 * (τ : ℝ) * η₀ * σ_g + 4 * σ_g) * (4 * (τ : ℝ) * η₀ * σ_g) +
    B_lin ^ 2 / (κ * η₀)
  have hrec (j : ℕ) : (∫ ω, ‖x (τ + (j + 1)) ω - xStar‖ ^ 2 ∂ν) ≤
      (1 - κ * η₀) * (∫ ω, ‖x (τ + j) ω - xStar‖ ^ 2 ∂ν) + R_mix :=
    finite_doeblin_one_step K μ hK_s hν hδ hδ1 hminor hq hκ hL_g hσ_g hη₀ hmono
      hg_bound hg_lip τ hlag hmix hstep x₀ j
  have hq0 : 0 ≤ 1 - κ * η₀ := by linarith
  have hR0 : 0 ≤ R_mix := by
    have h1 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
    have ht1 : 0 ≤ 2 * η₀ ^ 2 * σ_g ^ 2 := by positivity
    have ht2 : 0 ≤ 32 * (τ : ℝ) * η₀ ^ 2 * σ_g ^ 2 := by positivity
    have ht3 : 0 ≤ 4 * η₀ * (1 - δ) ^ τ * (16 * (τ : ℝ) * η₀ * σ_g + 4 * σ_g) *
        (4 * (τ : ℝ) * η₀ * σ_g) := by positivity
    have ht4 : 0 ≤ B_lin ^ 2 / (κ * η₀) := div_nonneg (sq_nonneg B_lin) (mul_pos hκ hη₀).le
    dsimp [R_mix]; linarith
  have hgeom : ∀ m : ℕ, (∫ ω, ‖x (τ + m) ω - xStar‖ ^ 2 ∂ν) ≤
      (1 - κ * η₀) ^ m * (∫ ω, ‖x τ ω - xStar‖ ^ 2 ∂ν) + R_mix / (κ * η₀) := by
    intro m
    induction m with
    | zero =>
      rw [Nat.add_zero, pow_zero, one_mul]
      exact le_add_of_nonneg_right (div_nonneg hR0 (mul_pos hκ hη₀).le)
    | succ m ih =>
      have hk := (hrec m).trans (add_le_add (mul_le_mul_of_nonneg_left ih hq0) le_rfl)
      refine hk.trans_eq ?_
      have hne : κ * η₀ ≠ 0 := (mul_pos hκ hη₀).ne'
      field_simp; ring
  exact hgeom k

end OptimizationDynamics.StochasticOptimization
