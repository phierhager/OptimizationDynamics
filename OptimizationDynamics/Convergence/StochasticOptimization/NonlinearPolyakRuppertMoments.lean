/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.StochasticApproximation
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Positivity.Finset

/-!
# Moment and remainder bounds for nonlinear Polyak–Ruppert averaging

Supporting moment (`L²` and `L⁴`), Abel-summation, and Hessian-linearization remainder bounds in
an arbitrary complete real Hilbert space `E` used by
`OptimizationDynamics.Convergence.StochasticOptimization.NonlinearPolyakRuppert` (`8.07`).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.StochasticOptimization

section NonlinearMomentHelpers

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- Conditional expectation of the inner product with a martingale difference vanishes. -/
@[folklore, nolint taxonomy]
theorem condExp_inner_zero_nl [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    {u ξ : Ω → E} (hu_m : StronglyMeasurable[m] u) (hu : MemLp u 2 μ) (hξ : MemLp ξ 2 μ)
    (hξ₀ : μ[ξ | m] =ᵐ[μ] 0) : μ[fun ω ↦ ⟪u ω, ξ ω⟫_ℝ | m] =ᵐ[μ] fun _ ↦ 0 := by
  have hint : Integrable (fun ω ↦ ⟪u ω, ξ ω⟫_ℝ) μ := by
    refine (hu.norm.integrable_sq.add hξ.norm.integrable_sq).mono'
      (hu.aestronglyMeasurable.inner hξ.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    change |⟪u ω, ξ ω⟫_ℝ| ≤ ‖u ω‖ ^ 2 + ‖ξ ω‖ ^ 2
    exact (abs_real_inner_le_norm _ _).trans
      (by nlinarith [sq_nonneg (‖u ω‖ - ‖ξ ω‖), norm_nonneg (u ω), norm_nonneg (ξ ω)])
  have h1 := condExp_bilin_of_stronglyMeasurable_left (μ := μ) (m := m) (innerSL ℝ)
    hu_m hint (hξ.integrable one_le_two)
  filter_upwards [h1, hξ₀] with ω hω h0
  change μ[fun ω' ↦ ⟪u ω', ξ ω'⟫_ℝ | m] ω = ⟪u ω, μ[ξ | m] ω⟫_ℝ at hω
  change μ[ξ | m] ω = 0 at h0
  rw [hω, h0, inner_zero_right]

/-- Minkowski's triangle inequality for real `L²` norms in square-root integral form. -/
@[folklore, nolint taxonomy]
theorem l2_add_le {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (∫ ω, (f ω + g ω) ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) + Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) := by
  have hfg : Integrable (fun ω ↦ f ω * g ω) μ := by
    refine (hf.integrable_sq.add hg.integrable_sq).mono'
      (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    change |f ω| * |g ω| ≤ f ω ^ 2 + g ω ^ 2
    nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω),
      abs_nonneg (f ω), abs_nonneg (g ω)]
  have hcs : ∫ ω, f ω * g ω ∂μ ≤
      Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) := by
    by_cases hA : ∫ ω, (f ω) ^ 2 ∂μ = 0
    · have hae : ∀ᵐ ω ∂μ, f ω = 0 := by
        have := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (f ω))
          hf.integrable_sq).mp hA
        filter_upwards [this] with ω hω; exact sq_eq_zero_iff.mp hω
      have h0 : ∫ ω, f ω * g ω ∂μ = 0 :=
        integral_eq_zero_of_ae (by filter_upwards [hae] with ω hω; simp [hω])
      rw [h0, hA, Real.sqrt_zero, zero_mul]
    · have hA_pos : 0 < ∫ ω, (f ω) ^ 2 ∂μ :=
        lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hA)
      let t := (∫ ω, f ω * g ω ∂μ) / (∫ ω, (f ω) ^ 2 ∂μ)
      have hnn : 0 ≤ ∫ ω, (t * f ω - g ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∫ ω, (t * f ω - g ω) ^ 2 ∂μ =
          t ^ 2 * ∫ ω, (f ω) ^ 2 ∂μ - 2 * t * ∫ ω, f ω * g ω ∂μ + ∫ ω, (g ω) ^ 2 ∂μ := by
        have h1 : (fun ω ↦ (t * f ω - g ω) ^ 2) =
            fun ω ↦ (t ^ 2 * (f ω) ^ 2 - 2 * t * (f ω * g ω)) + (g ω) ^ 2 := by ext ω; ring
        have hi1 : Integrable (fun ω ↦ t ^ 2 * (f ω) ^ 2) μ := hf.integrable_sq.const_mul _
        have hi2 : Integrable (fun ω ↦ 2 * t * (f ω * g ω)) μ := hfg.const_mul _
        rw [h1, integral_add (f := fun ω ↦ t ^ 2 * (f ω) ^ 2 - 2 * t * (f ω * g ω))
            (hi1.sub hi2) hg.integrable_sq,
          integral_sub (f := fun ω ↦ t ^ 2 * (f ω) ^ 2)
            (g := fun ω ↦ 2 * t * (f ω * g ω)) hi1 hi2,
          integral_const_mul, integral_const_mul]
      rw [hexp] at hnn
      have hsq : (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, (f ω) ^ 2 ∂μ) * (∫ ω, (g ω) ^ 2 ∂μ) := by
        dsimp [t] at hnn; field_simp [hA_pos.ne'] at hnn; nlinarith
      exact (Real.le_sqrt_of_sq_le hsq).trans_eq
        (Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _) _)
  have hexp : ∫ ω, (f ω + g ω) ^ 2 ∂μ =
      ∫ ω, (f ω) ^ 2 ∂μ + 2 * ∫ ω, f ω * g ω ∂μ + ∫ ω, (g ω) ^ 2 ∂μ := by
    have h1 : (fun ω ↦ (f ω + g ω) ^ 2) =
        fun ω ↦ ((f ω) ^ 2 + 2 * (f ω * g ω)) + (g ω) ^ 2 := by ext ω; ring
    have hi2 : Integrable (fun ω ↦ 2 * (f ω * g ω)) μ := hfg.const_mul 2
    rw [h1, integral_add (f := fun ω ↦ (f ω) ^ 2 + 2 * (f ω * g ω))
        (hf.integrable_sq.add hi2) hg.integrable_sq,
      integral_add (f := fun ω ↦ (f ω) ^ 2) (g := fun ω ↦ 2 * (f ω * g ω))
        hf.integrable_sq hi2,
      integral_const_mul]
  rw [hexp]
  have h1 : ∫ ω, (f ω) ^ 2 ∂μ + 2 * ∫ ω, f ω * g ω ∂μ + ∫ ω, (g ω) ^ 2 ∂μ ≤
      (Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) + Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ)) ^ 2 := by
    have hsf := Real.sq_sqrt (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (f ω))
    have hsg := Real.sq_sqrt (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (g ω))
    nlinarith [hcs, hsf, hsg]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma l2_norm_add_le {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (∫ ω, ‖f ω + g ω‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) + Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ) := by
  have hpt : ∀ ω, ‖f ω + g ω‖ ^ 2 ≤ (‖f ω‖ + ‖g ω‖) ^ 2 := fun ω ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le _ _)
  have hm := integral_mono (hf.add hg).norm.integrable_sq (hf.norm.add hg.norm).integrable_sq hpt
  exact (Real.sqrt_le_sqrt hm).trans (l2_add_le hf.norm hg.norm)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma l2_norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Ω → E)
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    Real.sqrt (∫ ω, ‖∑ i ∈ s, f i ω‖ ^ 2 ∂μ) ≤
      ∑ i ∈ s, Real.sqrt (∫ ω, ‖f i ω‖ ^ 2 ∂μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa := hf a (mem_insert_self a s)
    have hfs : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ :=
      memLp_finsetSum s fun i hi ↦ hf i (mem_insert_of_mem hi)
    exact (l2_norm_add_le hfa hfs).trans
      (by linarith [ih fun i hi ↦ hf i (mem_insert_of_mem hi)])

private lemma polyak_step_recurrence' {e : ℕ → ℝ} {γ α β p C_r : ℝ}
    (hγ : 1 ≤ γ) (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hp : 0 < p) (_ : 0 ≤ C_r)
    (_ : ∀ k, 0 ≤ e k)
    (hstep : ∀ k, e (k + 1) ≤ (1 - β / ((k : ℝ) + γ) ^ α) * e k +
      C_r / ((k : ℝ) + γ) ^ (p + α)) :
    ∃ M ≥ 0, ∀ k, e k ≤ M / ((k : ℝ) + γ) ^ p := by
  have hdiff : Tendsto (fun k : ℕ ↦ ((k : ℝ) + γ) ^ (α - 1)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).congr fun k ↦ by
        dsimp only [Function.comp_apply]; congr 1; ring
  have hα_tend : Tendsto (fun k : ℕ ↦ β / ((k : ℝ) + γ) ^ α) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ ↦ ((k : ℝ) + γ) ^ (-α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα0).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hmul : Tendsto (fun k : ℕ ↦ β * ((k : ℝ) + γ) ^ (-α)) atTop (𝓝 0) := by
      simpa using ht.const_mul β
    exact hmul.congr fun k ↦ by
      rw [Real.rpow_neg (by linarith [Nat.cast_nonneg (α := ℝ) k]), div_eq_mul_inv]
  have hev1 : ∀ᶠ k : ℕ in atTop, β / ((k : ℝ) + γ) ^ α ≤ 1 :=
    hα_tend.eventually (ge_mem_nhds zero_lt_one)
  have hev2 : ∀ᶠ k : ℕ in atTop, ((k : ℝ) + γ) ^ (α - 1) ≤ β / (2 * p) :=
    hdiff.eventually (ge_mem_nhds (by positivity))
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  let M_init := (Finset.range (k₀ + 1)).sup' Finset.nonempty_range_add_one
    fun k ↦ e k * ((k : ℝ) + γ) ^ p
  let M := max (max M_init 0) (2 * C_r / β)
  have hM_nn : 0 ≤ M := (le_max_right M_init 0).trans (le_max_left _ _)
  have hM_ge : 2 * C_r / β ≤ M := le_max_right _ _
  refine ⟨M, hM_nn, fun k ↦ ?_⟩
  induction k with
  | zero =>
    have hpos : 0 < (((0 : ℕ) : ℝ) + γ) ^ p := Real.rpow_pos_of_pos (by simp; linarith) p
    have hsup : e 0 * (((0 : ℕ) : ℝ) + γ) ^ p ≤ M_init :=
      Finset.le_sup' (f := fun j ↦ e j * ((j : ℝ) + γ) ^ p) (mem_range.mpr (Nat.succ_pos k₀))
    exact (le_div_iff₀ hpos).mpr (hsup.trans ((le_max_left _ _).trans (le_max_left _ _)))
  | succ n ih =>
    by_cases hn : n < k₀
    · have hpos : 0 < (((n + 1 : ℕ) : ℝ) + γ) ^ p :=
        Real.rpow_pos_of_pos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) p
      have hsup : e (n + 1) * (((n + 1 : ℕ) : ℝ) + γ) ^ p ≤ M_init :=
        Finset.le_sup' (f := fun j ↦ e j * ((j : ℝ) + γ) ^ p) (mem_range.mpr (by omega))
      exact (le_div_iff₀ hpos).mpr (hsup.trans ((le_max_left _ _).trans (le_max_left _ _)))
    · have hge : k₀ ≤ n := not_lt.mp hn
      obtain ⟨hsm, hdm⟩ := hk₀ n hge
      have ht : 0 < (n : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have ht1 : 0 < ((n + 1 : ℕ) : ℝ) + γ := by push_cast; linarith
      have hdom : p / ((n : ℝ) + γ) ≤ β / (2 * ((n : ℝ) + γ) ^ α) := by
        have hmul2 : p * ((n : ℝ) + γ) ^ α ≤ β / 2 * ((n : ℝ) + γ) := by
          have := mul_le_mul_of_nonneg_right hdm (by positivity : 0 ≤ 2 * p * ((n : ℝ) + γ))
          have hl : ((n : ℝ) + γ) ^ (α - 1) * (2 * p * ((n : ℝ) + γ)) =
              2 * p * ((n : ℝ) + γ) ^ α := by
            calc ((n : ℝ) + γ) ^ (α - 1) * (2 * p * ((n : ℝ) + γ))
                = 2 * p * (((n : ℝ) + γ) ^ (α - 1) * ((n : ℝ) + γ)) := by ring
              _ = 2 * p * ((n : ℝ) + γ) ^ α := by
                  rw [← Real.rpow_add_one ht.ne']; congr 2; ring
          have hr : β / (2 * p) * (2 * p * ((n : ℝ) + γ)) = β * ((n : ℝ) + γ) := by
            field_simp [hp.ne']
          linarith
        rw [div_le_div_iff₀ ht (by positivity)]
        linarith
      have hrat : (1 - β / (2 * ((n : ℝ) + γ) ^ α)) *
          ((((n + 1 : ℕ) : ℝ) + γ) / ((n : ℝ) + γ)) ^ p ≤ 1 := by
        have h1 : (((n + 1 : ℕ) : ℝ) + γ) / ((n : ℝ) + γ) = 1 + 1 / ((n : ℝ) + γ) := by
          push_cast; field_simp [ht.ne']; ring
        rw [h1]
        have hpow : (1 + 1 / ((n : ℝ) + γ)) ^ p ≤ Real.exp (p / ((n : ℝ) + γ)) :=
          calc (1 + 1 / ((n : ℝ) + γ)) ^ p ≤ (Real.exp (1 / ((n : ℝ) + γ))) ^ p :=
                Real.rpow_le_rpow (by positivity)
                  (by linarith [Real.add_one_le_exp (1 / ((n : ℝ) + γ))]) hp.le
            _ = Real.exp (p / ((n : ℝ) + γ)) := by rw [← Real.exp_mul]; congr 1; ring
        have h2 : 1 - β / (2 * ((n : ℝ) + γ) ^ α) ≤
            Real.exp (-(β / (2 * ((n : ℝ) + γ) ^ α))) := by
          linarith [Real.add_one_le_exp (-(β / (2 * ((n : ℝ) + γ) ^ α)))]
        have hnn1 : 0 ≤ 1 - β / (2 * ((n : ℝ) + γ) ^ α) := by
          have : β / (2 * ((n : ℝ) + γ) ^ α) = (1 / 2) * (β / ((n : ℝ) + γ) ^ α) := by ring
          linarith
        calc (1 - β / (2 * ((n : ℝ) + γ) ^ α)) * (1 + 1 / ((n : ℝ) + γ)) ^ p
            ≤ Real.exp (-(β / (2 * ((n : ℝ) + γ) ^ α))) * Real.exp (p / ((n : ℝ) + γ)) :=
              mul_le_mul h2 hpow (by positivity) (by positivity)
          _ = Real.exp (p / ((n : ℝ) + γ) - β / (2 * ((n : ℝ) + γ) ^ α)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
          _ = 1 := Real.exp_zero
      have hC_le : C_r ≤ β / 2 * M := by
        have := (div_le_iff₀' hβ).mp hM_ge; linarith
      have hmid : (1 - β / ((n : ℝ) + γ) ^ α) * (M / ((n : ℝ) + γ) ^ p) +
          C_r / ((n : ℝ) + γ) ^ (p + α) ≤
          (1 - β / (2 * ((n : ℝ) + γ) ^ α)) * (M / ((n : ℝ) + γ) ^ p) := by
        rw [Real.rpow_add ht, show C_r / (((n : ℝ) + γ) ^ p * ((n : ℝ) + γ) ^ α) =
          (C_r / ((n : ℝ) + γ) ^ α) / ((n : ℝ) + γ) ^ p by ring]
        have hterm : C_r / ((n : ℝ) + γ) ^ α ≤ (β / (2 * ((n : ℝ) + γ) ^ α)) * M := by
          have : (β / (2 * ((n : ℝ) + γ) ^ α)) * M = (β / 2 * M) / ((n : ℝ) + γ) ^ α := by ring
          rw [this]; exact div_le_div_of_nonneg_right hC_le (Real.rpow_nonneg ht.le _)
        have hpos_p : 0 < ((n : ℝ) + γ) ^ p := Real.rpow_pos_of_pos ht p
        have hsub : (C_r / ((n : ℝ) + γ) ^ α) / ((n : ℝ) + γ) ^ p ≤
            (β / (2 * ((n : ℝ) + γ) ^ α)) * (M / ((n : ℝ) + γ) ^ p) := by
          calc (C_r / ((n : ℝ) + γ) ^ α) / ((n : ℝ) + γ) ^ p
              ≤ ((β / (2 * ((n : ℝ) + γ) ^ α)) * M) / ((n : ℝ) + γ) ^ p :=
                div_le_div_of_nonneg_right hterm hpos_p.le
            _ = (β / (2 * ((n : ℝ) + γ) ^ α)) * (M / ((n : ℝ) + γ) ^ p) := by ring
        have heq_m : (1 - β / ((n : ℝ) + γ) ^ α) * (M / ((n : ℝ) + γ) ^ p) +
            (β / (2 * ((n : ℝ) + γ) ^ α)) * (M / ((n : ℝ) + γ) ^ p) =
            (1 - β / (2 * ((n : ℝ) + γ) ^ α)) * (M / ((n : ℝ) + γ) ^ p) := by ring
        linarith only [hsub, heq_m]
      have hfinal : (1 - β / (2 * ((n : ℝ) + γ) ^ α)) * (M / ((n : ℝ) + γ) ^ p) ≤
          M / (((n + 1 : ℕ) : ℝ) + γ) ^ p := by
        have hpos_p : 0 < ((n : ℝ) + γ) ^ p := Real.rpow_pos_of_pos ht p
        have hpos_p1 : 0 < (((n + 1 : ℕ) : ℝ) + γ) ^ p := Real.rpow_pos_of_pos ht1 p
        have := mul_le_mul_of_nonneg_right hrat (div_nonneg hM_nn hpos_p1.le)
        rw [Real.div_rpow ht1.le ht.le] at this
        have hrew : (1 - β / (2 * ((n : ℝ) + γ) ^ α)) *
            ((((n + 1 : ℕ) : ℝ) + γ) ^ p / ((n : ℝ) + γ) ^ p) *
            (M / (((n + 1 : ℕ) : ℝ) + γ) ^ p) =
            (1 - β / (2 * ((n : ℝ) + γ) ^ α)) * (M / ((n : ℝ) + γ) ^ p) := by
          field_simp [hpos_p.ne', hpos_p1.ne']
        linarith
      calc e (n + 1) ≤ (1 - β / ((n : ℝ) + γ) ^ α) * e n +
              C_r / ((n : ℝ) + γ) ^ (p + α) := hstep n
        _ ≤ (1 - β / ((n : ℝ) + γ) ^ α) * (M / ((n : ℝ) + γ) ^ p) +
              C_r / ((n : ℝ) + γ) ^ (p + α) := by
            linarith [mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - β / ((n : ℝ) + γ) ^ α)]
        _ ≤ (1 - β / (2 * ((n : ℝ) + γ) ^ α)) * (M / ((n : ℝ) + γ) ^ p) := hmid
        _ ≤ M / (((n + 1 : ℕ) : ℝ) + γ) ^ p := hfinal

private lemma hilbert_nonlinear_quartic [IsProbabilityMeasure μ]
    {F : E → E} {xStar : E} {κ L C c_η γ α M₂ : ℝ}
    (hκ : 0 < κ) (hL : 0 ≤ L) (hC : 0 ≤ C) (hc_η : 0 < c_η)
    (hγ : 1 ≤ γ) (hα0 : 0 < α) (hα1 : α < 1) (hκL : κ ≤ L)
    (hF_mono : ∀ v, κ * ‖v - xStar‖ ^ 2 ≤ ⟪F v, v - xStar⟫_ℝ)
    (hF_lip : ∀ v, ‖F v‖ ≤ L * ‖v - xStar‖)
    (hFc : Continuous F)
    {ξ : ℕ → Ω → E} (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_bd : ∀ k, ∀ᵐ ω ∂μ, ‖ξ k ω‖ ≤ C)
    (x₀ : E)
    (hreg : ∀ k, StronglyMeasurable[ℱ k]
      (robbinsMonro F (fun k ↦ c_η / ((k : ℝ) + γ) ^ α) ξ (fun _ ↦ x₀) k) ∧
      MemLp (robbinsMonro F (fun k ↦ c_η / ((k : ℝ) + γ) ^ α) ξ (fun _ ↦ x₀) k) 2 μ ∧
      MemLp (robbinsMonro F (fun k ↦ c_η / ((k : ℝ) + γ) ^ α) ξ (fun _ ↦ x₀) k) 4 μ)
    (hM₂_nn : 0 ≤ M₂)
    (hM₂ : ∀ k, ∫ ω,
      ‖robbinsMonro F (fun k ↦ c_η / ((k : ℝ) + γ) ^ α) ξ (fun _ ↦ x₀) k ω - xStar‖ ^ 2 ∂μ ≤
        M₂ / ((k : ℝ) + γ) ^ α) :
    let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    ∃ M₄ ≥ 0, ∀ k, ∫ ω, ‖x k ω - xStar‖ ^ 4 ∂μ ≤ M₄ / ((k : ℝ) + γ) ^ (2 * α) := by
  let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  have hη_nn : ∀ k, 0 ≤ η k := fun k ↦
    div_nonneg hc_η.le (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) _)
  have hξ_lp : ∀ k p, MemLp (ξ k) p μ := fun k p ↦
    (memLp_const C).of_le ((hξ_m k).mono (ℱ.le (k + 1))).aestronglyMeasurable (by
      filter_upwards [hξ_bd k] with ω hω; rwa [Real.norm_of_nonneg hC])
  have hα_tend : Tendsto (fun k : ℕ ↦ η k) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ ↦ ((k : ℝ) + γ) ^ (-α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα0).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hmul : Tendsto (fun k : ℕ ↦ c_η * ((k : ℝ) + γ) ^ (-α)) atTop (𝓝 0) := by
      simpa using ht.const_mul c_η
    exact hmul.congr fun k ↦ by
      dsimp [η]; rw [Real.rpow_neg (by linarith [Nat.cast_nonneg (α := ℝ) k]), div_eq_mul_inv]
  obtain ⟨k₄, hk₄⟩ := Filter.eventually_atTop.mp
    (hα_tend.eventually (ge_mem_nhds (by positivity : 0 < κ / (2 * (L ^ 2 + 1)))))
  let e4 : ℕ → ℝ := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 4 ∂μ
  have he4_nn : ∀ k, 0 ≤ e4 k := fun k ↦ integral_nonneg fun _ ↦ by positivity
  have htail4 : ∀ k ≥ k₄, e4 (k + 1) ≤
      (1 - (κ * c_η) / ((k : ℝ) + γ) ^ α) * e4 k +
        (8 * (1 + L ^ 2 * c_η ^ 2) * C ^ 2 * M₂ * c_η ^ 2 + 3 * C ^ 4 * c_η ^ 4) /
          ((k : ℝ) + γ) ^ (2 * α + α) := by
    intro k hk
    let u : Ω → E := fun ω ↦ x k ω - xStar - η k • F (x k ω)
    let v : Ω → E := fun ω ↦ -(η k • ξ k ω)
    have hF4 : MemLp (fun ω ↦ F (x k ω)) 4 μ :=
      (((hreg k).2.2.sub (memLp_const xStar)).norm.const_mul L).of_le
        (hFc.comp_stronglyMeasurable ((hreg k).1.mono (ℱ.le k))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg hL (norm_nonneg _))]; exact hF_lip _)
    have hu_m : StronglyMeasurable[ℱ k] u :=
      ((hreg k).1.sub stronglyMeasurable_const).sub
        ((hFc.comp_stronglyMeasurable (hreg k).1).const_smul (η k))
    have hu4 : MemLp u 4 μ := ((hreg k).2.2.sub (memLp_const xStar)).sub (hF4.const_smul (η k))
    have hiu4 : Integrable (fun ω ↦ ‖u ω‖ ^ 4) μ := by
      simpa using hu4.integrable_norm_rpow (by norm_num) (by norm_num)
    have hpt4 : ∀ ω, ‖x (k + 1) ω - xStar‖ ^ 4 ≤
        ‖u ω‖ ^ 4 + 4 * ‖u ω‖ ^ 2 * ⟪u ω, v ω⟫_ℝ +
          8 * ‖u ω‖ ^ 2 * ‖v ω‖ ^ 2 + 3 * ‖v ω‖ ^ 4 := fun ω ↦ by
      have heq : x (k + 1) ω - xStar = u ω + v ω := by
        dsimp [u, v, x]; rw [robbinsMonro_succ, smul_add]; abel
      rw [heq, show ‖u ω + v ω‖ ^ 4 = (‖u ω + v ω‖ ^ 2) ^ 2 by ring, norm_add_sq_real]
      have hcs : |⟪u ω, v ω⟫_ℝ| ≤ ‖u ω‖ * ‖v ω‖ := abs_real_inner_le_norm _ _
      have h1 : ⟪u ω, v ω⟫_ℝ ^ 2 ≤ ‖u ω‖ ^ 2 * ‖v ω‖ ^ 2 := by
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hcs
          |>.trans_eq (mul_pow _ _ _)
      have h2 : 4 * ⟪u ω, v ω⟫_ℝ * ‖v ω‖ ^ 2 ≤ 2 * ‖u ω‖ ^ 2 * ‖v ω‖ ^ 2 + 2 * ‖v ω‖ ^ 4 := by
        have : ⟪u ω, v ω⟫_ℝ ≤ ‖u ω‖ * ‖v ω‖ := (le_abs_self _).trans hcs
        nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖), sq_nonneg ‖v ω‖]
      nlinarith [h1, h2]
    let w : Ω → E := fun ω ↦ (4 * ‖u ω‖ ^ 2) • u ω
    have hw_m : StronglyMeasurable[ℱ k] w := ((hu_m.norm.pow 2).const_mul 4).smul hu_m
    have hv_lp : MemLp v (ENNReal.ofReal 4) μ := by
      have h : MemLp (fun ω ↦ -(η k • ξ k ω)) 4 μ := ((hξ_lp k 4).const_smul (η k)).neg
      rwa [show ENNReal.ofReal 4 = 4 by norm_num]
    have hw_lp : MemLp w (ENNReal.ofReal (4 / 3)) μ := by
      have hint : Integrable (fun ω ↦ ‖w ω‖ ^ (4 / 3 : ℝ)) μ := by
        have heq : (fun ω ↦ ‖w ω‖ ^ (4 / 3 : ℝ)) =
            fun ω ↦ (4 : ℝ) ^ (4 / 3 : ℝ) * ‖u ω‖ ^ 4 := by
          ext ω; dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (by positivity),
            show 4 * ‖u ω‖ ^ 2 * ‖u ω‖ = 4 * ‖u ω‖ ^ 3 by ring,
            Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_natCast ‖u ω‖ 3, ← Real.rpow_mul (norm_nonneg _)]
          norm_num
        rw [heq]; exact hiu4.const_mul _
      exact (integrable_norm_rpow_iff (hw_m.mono (ℱ.le k)).aestronglyMeasurable
        (by norm_num) (by norm_num)).mp
        (by simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 3)] using hint)
    have hconj : (ENNReal.ofReal 4).HolderConjugate (ENNReal.ofReal (4 / 3)) :=
      (show Real.HolderConjugate 4 (4 / 3) by constructor <;> norm_num).ennrealOfReal
    have : (ENNReal.ofReal (4 / 3)).HolderConjugate (ENNReal.ofReal 4) := hconj.symm
    have hi_lin : Integrable (fun ω ↦ 4 * ‖u ω‖ ^ 2 * ⟪u ω, v ω⟫_ℝ) μ := by
      refine (hw_lp.norm.integrable_mul hv_lp.norm).mono'
        (((((hu_m.mono (ℱ.le k)).norm.pow 2).const_mul 4).aestronglyMeasurable).mul
          ((hu_m.mono (ℱ.le k)).aestronglyMeasurable.inner hv_lp.aestronglyMeasurable))
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
          change 4 * ‖u ω‖ ^ 2 * |⟪u ω, v ω⟫_ℝ| ≤ ‖w ω‖ * ‖v ω‖
          have hnw : ‖w ω‖ = 4 * ‖u ω‖ ^ 2 * ‖u ω‖ := by
            dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          rw [hnw]
          exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)).trans_eq
            (by ring))
    have hlin_zero : ∫ ω, 4 * ‖u ω‖ ^ 2 * ⟪u ω, v ω⟫_ℝ ∂μ = 0 := by
      have hrew : (fun ω ↦ 4 * ‖u ω‖ ^ 2 * ⟪u ω, v ω⟫_ℝ) = fun ω ↦ ⟪w ω, v ω⟫_ℝ := by
        ext ω; dsimp [w]; rw [real_inner_smul_left]
      have hint_in : Integrable (fun ω ↦ ⟪w ω, v ω⟫_ℝ) μ := hrew ▸ hi_lin
      have hv0 : μ[v | ℱ k] =ᵐ[μ] 0 := by
        have h1 := condExp_smul (μ := μ) (-η k) (ξ k) (ℱ k)
        have heqv : v = fun ω ↦ (-η k) • ξ k ω := by ext ω; dsimp [v]; module
        rw [heqv]
        filter_upwards [h1, hξ_zero k] with ω h1w h0w
        change μ[fun ω' ↦ (-η k) • ξ k ω' | ℱ k] ω = (-η k) • μ[ξ k | ℱ k] ω at h1w
        change μ[ξ k | ℱ k] ω = 0 at h0w
        simp only [Pi.zero_apply]
        rw [h1w, h0w, smul_zero]
      have hcb := condExp_bilin_of_stronglyMeasurable_left (μ := μ) (m := ℱ k) (innerSL ℝ)
        hw_m hint_in (hv_lp.integrable (by norm_num))
      rw [hrew, ← integral_condExp (ℱ.le k)]
      exact integral_eq_zero_of_ae (by
        filter_upwards [hcb, hv0] with ω h1w h0w
        change μ[fun ω' ↦ ⟪w ω', v ω'⟫_ℝ | ℱ k] ω = ⟪w ω, μ[v | ℱ k] ω⟫_ℝ at h1w
        change μ[v | ℱ k] ω = 0 at h0w
        simp only [Pi.zero_apply]
        rw [h1w, h0w, inner_zero_right])
    have hηk : (L ^ 2 + 1) * η k ≤ κ / 2 := by
      calc (L ^ 2 + 1) * η k ≤ (L ^ 2 + 1) * (κ / (2 * (L ^ 2 + 1))) :=
            mul_le_mul_of_nonneg_left (hk₄ k hk) (by positivity)
        _ = κ / 2 := by field_simp [(show L ^ 2 + 1 ≠ 0 by positivity)]
    have hu2_bd : ∀ ω, ‖u ω‖ ^ 2 ≤ (1 - κ * η k) * ‖x k ω - xStar‖ ^ 2 := fun ω ↦ by
      dsimp [u]
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
        Real.norm_of_nonneg (hη_nn k), mul_pow]
      have hFsq : ‖F (x k ω)‖ ^ 2 ≤ L ^ 2 * ‖x k ω - xStar‖ ^ 2 := by
        have := (sq_le_sq₀ (norm_nonneg (F (x k ω)))
          (mul_nonneg hL (norm_nonneg (x k ω - xStar)))).mpr (hF_lip (x k ω))
        rwa [mul_pow] at this
      have h1 := mul_le_mul_of_nonneg_left (hF_mono (x k ω))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hη_nn k))
      have h2 := mul_le_mul_of_nonneg_left hFsq (sq_nonneg (η k))
      have h4 : η k * (L ^ 2 * η k) ≤ η k * κ := by nlinarith [hη_nn k, hηk, hκ]
      nlinarith [h1, h2, h4, sq_nonneg ‖x k ω - xStar‖]
    have hu2_crude : ∀ ω, ‖u ω‖ ^ 2 ≤ (1 + L ^ 2 * c_η ^ 2) * ‖x k ω - xStar‖ ^ 2 := fun ω ↦ by
      have : 1 - κ * η k ≤ 1 + L ^ 2 * c_η ^ 2 := by nlinarith [hκ, hη_nn k, sq_nonneg (L * c_η)]
      exact (hu2_bd ω).trans (mul_le_mul_of_nonneg_right this (sq_nonneg _))
    have hu4_clean : ∀ ω, ‖u ω‖ ^ 4 ≤ (1 - κ * η k) * ‖x k ω - xStar‖ ^ 4 := fun ω ↦ by
      have h1nn : 0 ≤ 1 - κ * η k := by
        have hκ2 : κ ^ 2 ≤ L ^ 2 := (sq_le_sq₀ hκ.le hL).mpr hκL
        nlinarith [hηk, hη_nn k, hκ]
      have h1le : 1 - κ * η k ≤ 1 := by nlinarith [hκ, hη_nn k]
      have hsq : ‖u ω‖ ^ 4 ≤ ((1 - κ * η k) * ‖x k ω - xStar‖ ^ 2) ^ 2 := by
        have h1 := (sq_le_sq₀ (sq_nonneg ‖u ω‖) (mul_nonneg h1nn (sq_nonneg _))).mpr (hu2_bd ω)
        simpa [show (‖u ω‖ ^ 2) ^ 2 = ‖u ω‖ ^ 4 by ring] using h1
      calc ‖u ω‖ ^ 4 ≤ (1 - κ * η k) ^ 2 * ‖x k ω - xStar‖ ^ 4 := by nlinarith [hsq]
        _ ≤ (1 - κ * η k) * ‖x k ω - xStar‖ ^ 4 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have hix4 : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 4) μ := by
      simpa using ((hreg k).2.2.sub (memLp_const xStar)).integrable_norm_rpow
        (by norm_num) (by norm_num)
    have hix2 : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ :=
      ((hreg k).2.1.sub (memLp_const xStar)).norm.integrable_sq
    have hix4_1 : Integrable (fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 4) μ := by
      simpa using ((hreg (k + 1)).2.2.sub (memLp_const xStar)).integrable_norm_rpow
        (by norm_num) (by norm_num)
    have hi_mid : Integrable (fun ω ↦ 8 * ‖u ω‖ ^ 2 * ‖v ω‖ ^ 2) μ :=
      (hix2.const_mul (8 * (1 + L ^ 2 * c_η ^ 2) * C ^ 2 * η k ^ 2)).mono'
        (((hu_m.mono (ℱ.le k)).norm.pow 2).const_mul 8 |>.mul
          (((hξ_m k).mono (ℱ.le (k + 1))).const_smul (η k) |>.neg.norm.pow 2)
          |>.aestronglyMeasurable) (by
          filter_upwards [hξ_bd k] with ω hω
          rw [Real.norm_of_nonneg (by positivity)]
          have hv2 : ‖v ω‖ ^ 2 ≤ C ^ 2 * η k ^ 2 := by
            dsimp [v]; rw [norm_neg, norm_smul, Real.norm_of_nonneg (hη_nn k), mul_pow]
            have := (sq_le_sq₀ (norm_nonneg _) hC).mpr hω; nlinarith [sq_nonneg (η k)]
          nlinarith [hu2_crude ω, hv2, sq_nonneg ‖u ω‖])
    have hi_v4 : Integrable (fun ω ↦ 3 * ‖v ω‖ ^ 4) μ :=
      (integrable_const (3 * C ^ 4 * η k ^ 4)).mono'
        ((((hξ_m k).mono (ℱ.le (k + 1))).const_smul (η k) |>.neg.norm.pow 4).const_mul 3
          |>.aestronglyMeasurable) (by
          filter_upwards [hξ_bd k] with ω hω
          rw [Real.norm_of_nonneg (by positivity)]
          have hv4 : ‖v ω‖ ^ 4 ≤ C ^ 4 * η k ^ 4 := by
            dsimp [v]; rw [norm_neg, norm_smul, Real.norm_of_nonneg (hη_nn k), mul_pow]
            have := pow_le_pow_left₀ (norm_nonneg _) hω 4; nlinarith [pow_nonneg (hη_nn k) 4]
          linarith)
    have hsum_int : Integrable (fun ω ↦ ‖u ω‖ ^ 4 + 4 * ‖u ω‖ ^ 2 * ⟪u ω, v ω⟫_ℝ +
        8 * ‖u ω‖ ^ 2 * ‖v ω‖ ^ 2 + 3 * ‖v ω‖ ^ 4) μ :=
      ((hiu4.add hi_lin).add hi_mid).add hi_v4
    have hint_ineq : e4 (k + 1) ≤ ∫ ω, ‖u ω‖ ^ 4 ∂μ +
        ∫ ω, 8 * ‖u ω‖ ^ 2 * ‖v ω‖ ^ 2 ∂μ + ∫ ω, 3 * ‖v ω‖ ^ 4 ∂μ := by
      have hm := integral_mono hix4_1 hsum_int hpt4
      have hi12 : Integrable (fun ω ↦ ‖u ω‖ ^ 4 + 4 * ‖u ω‖ ^ 2 * ⟪u ω, v ω⟫_ℝ) μ :=
        hiu4.add hi_lin
      have hi123 : Integrable (fun ω ↦ ‖u ω‖ ^ 4 + 4 * ‖u ω‖ ^ 2 * ⟪u ω, v ω⟫_ℝ +
          8 * ‖u ω‖ ^ 2 * ‖v ω‖ ^ 2) μ := hi12.add hi_mid
      rw [integral_add hi123 hi_v4, integral_add hi12 hi_mid,
        integral_add hiu4 hi_lin, hlin_zero, add_zero] at hm
      exact hm
    have h1 : ∫ ω, ‖u ω‖ ^ 4 ∂μ ≤ (1 - κ * η k) * e4 k := by
      calc ∫ ω, ‖u ω‖ ^ 4 ∂μ ≤ ∫ ω, (1 - κ * η k) * ‖x k ω - xStar‖ ^ 4 ∂μ :=
            integral_mono hiu4 (hix4.const_mul _) hu4_clean
        _ = _ := integral_const_mul _ _
    have h2 : ∫ ω, 8 * ‖u ω‖ ^ 2 * ‖v ω‖ ^ 2 ∂μ ≤
        8 * (1 + L ^ 2 * c_η ^ 2) * C ^ 2 * η k ^ 2 * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ := by
      calc ∫ ω, 8 * ‖u ω‖ ^ 2 * ‖v ω‖ ^ 2 ∂μ
          ≤ ∫ ω, 8 * (1 + L ^ 2 * c_η ^ 2) * C ^ 2 * η k ^ 2 * ‖x k ω - xStar‖ ^ 2 ∂μ :=
            integral_mono_ae hi_mid (hix2.const_mul _) (by
              filter_upwards [hξ_bd k] with ω hω
              have hv2 : ‖v ω‖ ^ 2 ≤ C ^ 2 * η k ^ 2 := by
                dsimp [v]; rw [norm_neg, norm_smul, Real.norm_of_nonneg (hη_nn k), mul_pow]
                have := (sq_le_sq₀ (norm_nonneg _) hC).mpr hω; nlinarith [sq_nonneg (η k)]
              nlinarith [hu2_crude ω, hv2, sq_nonneg ‖u ω‖])
        _ = _ := integral_const_mul _ _
    have h3 : ∫ ω, 3 * ‖v ω‖ ^ 4 ∂μ ≤ 3 * C ^ 4 * η k ^ 4 := by
      calc ∫ ω, 3 * ‖v ω‖ ^ 4 ∂μ ≤ ∫ _, 3 * C ^ 4 * η k ^ 4 ∂μ :=
            integral_mono_ae hi_v4 (integrable_const _) (by
              filter_upwards [hξ_bd k] with ω hω
              have hv4 : ‖v ω‖ ^ 4 ≤ C ^ 4 * η k ^ 4 := by
                dsimp [v]; rw [norm_neg, norm_smul, Real.norm_of_nonneg (hη_nn k), mul_pow]
                have hp4 := pow_le_pow_left₀ (norm_nonneg _) hω 4
                rw [mul_comm (η k ^ 4) _]
                exact mul_le_mul_of_nonneg_right hp4 (pow_nonneg (hη_nn k) 4)
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left hv4 (by norm_num : (0 : ℝ) ≤ 3))
        _ = _ := by simp
    have ht_pos : 0 < (k : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpow_3 : η k ^ 2 / ((k : ℝ) + γ) ^ α = c_η ^ 2 / ((k : ℝ) + γ) ^ (2 * α + α) := by
      dsimp [η]; rw [div_pow, div_div]; congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]
      congr 1; push_cast; ring
    have hpow_4 : η k ^ 4 ≤ c_η ^ 4 / ((k : ℝ) + γ) ^ (2 * α + α) := by
      dsimp [η]; rw [div_pow]
      have hle : ((k : ℝ) + γ) ^ (2 * α + α) ≤ (((k : ℝ) + γ) ^ α) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le
          (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by push_cast; linarith)
      exact div_le_div_of_nonneg_left (pow_nonneg hc_η.le 4) (Real.rpow_pos_of_pos ht_pos _) hle
    have hrate2 := h2.trans (mul_le_mul_of_nonneg_left (hM₂ k) (by positivity))
    have heq_a : κ * η k = (κ * c_η) / ((k : ℝ) + γ) ^ α := by dsimp [η]; ring
    have hterm2 : 8 * (1 + L ^ 2 * c_η ^ 2) * C ^ 2 * η k ^ 2 * (M₂ / ((k : ℝ) + γ) ^ α) =
        (8 * (1 + L ^ 2 * c_η ^ 2) * C ^ 2 * M₂ * c_η ^ 2) / ((k : ℝ) + γ) ^ (2 * α + α) := by
      calc 8 * (1 + L ^ 2 * c_η ^ 2) * C ^ 2 * η k ^ 2 * (M₂ / ((k : ℝ) + γ) ^ α)
          = 8 * (1 + L ^ 2 * c_η ^ 2) * C ^ 2 * M₂ * (η k ^ 2 / ((k : ℝ) + γ) ^ α) := by ring
        _ = 8 * (1 + L ^ 2 * c_η ^ 2) * C ^ 2 * M₂ *
              (c_η ^ 2 / ((k : ℝ) + γ) ^ (2 * α + α)) := by rw [hpow_3]
        _ = _ := by ring
    have hterm3 : 3 * C ^ 4 * η k ^ 4 ≤ (3 * C ^ 4 * c_η ^ 4) / ((k : ℝ) + γ) ^ (2 * α + α) := by
      calc 3 * C ^ 4 * η k ^ 4 ≤ 3 * C ^ 4 * (c_η ^ 4 / ((k : ℝ) + γ) ^ (2 * α + α)) :=
            mul_le_mul_of_nonneg_left hpow_4 (mul_nonneg (by norm_num) (pow_nonneg hC 4))
        _ = _ := by ring
    calc e4 (k + 1) ≤ ∫ ω, ‖u ω‖ ^ 4 ∂μ + ∫ ω, 8 * ‖u ω‖ ^ 2 * ‖v ω‖ ^ 2 ∂μ +
            ∫ ω, 3 * ‖v ω‖ ^ 4 ∂μ := hint_ineq
      _ ≤ (1 - κ * η k) * e4 k +
            (8 * (1 + L ^ 2 * c_η ^ 2) * C ^ 2 * M₂ * c_η ^ 2) / ((k : ℝ) + γ) ^ (2 * α + α) +
            (3 * C ^ 4 * c_η ^ 4) / ((k : ℝ) + γ) ^ (2 * α + α) := by
          linarith only [h1, hrate2, h3, hterm2, hterm3]
      _ = (1 - (κ * c_η) / ((k : ℝ) + γ) ^ α) * e4 k +
            (8 * (1 + L ^ 2 * c_η ^ 2) * C ^ 2 * M₂ * c_η ^ 2 + 3 * C ^ 4 * c_η ^ 4) /
              ((k : ℝ) + γ) ^ (2 * α + α) := by rw [heq_a]; ring
  let e_shift : ℕ → ℝ := fun j ↦ e4 (k₄ + j)
  let C4 := 8 * (1 + L ^ 2 * c_η ^ 2) * C ^ 2 * M₂ * c_η ^ 2 + 3 * C ^ 4 * c_η ^ 4
  obtain ⟨Ms, hMs_nn, hMs⟩ := polyak_step_recurrence'
    (e := e_shift) (γ := (k₄ : ℝ) + γ) (α := α) (β := κ * c_η) (p := 2 * α) (C_r := C4)
    (by linarith [Nat.cast_nonneg (α := ℝ) k₄]) hα0 hα1 (mul_pos hκ hc_η) (by linarith)
    (by dsimp [C4]; positivity) (fun j ↦ he4_nn _) (fun j ↦ by
      have h := htail4 (k₄ + j) (by omega)
      have hadd : ((k₄ + j : ℕ) : ℝ) + γ = (j : ℝ) + ((k₄ : ℝ) + γ) := by push_cast; ring
      have hadd1 : (k₄ + (j + 1) : ℕ) = (k₄ + j) + 1 := by omega
      dsimp [e_shift, C4]; rw [hadd1, ← hadd]; exact h)
  let M_pre := (Finset.range (k₄ + 1)).sup' Finset.nonempty_range_add_one
    fun k ↦ e4 k * ((k : ℝ) + γ) ^ (2 * α)
  refine ⟨max Ms (max M_pre 0), hMs_nn.trans (le_max_left _ _), fun k ↦ ?_⟩
  by_cases hk : k ≤ k₄
  · have hpos : 0 < ((k : ℝ) + γ) ^ (2 * α) :=
      Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (2 * α)
    have hsup : e4 k * ((k : ℝ) + γ) ^ (2 * α) ≤ M_pre :=
      Finset.le_sup' (f := fun j ↦ e4 j * ((j : ℝ) + γ) ^ (2 * α)) (mem_range.mpr (by omega))
    exact (le_div_iff₀ hpos).mpr (hsup.trans ((le_max_left _ _).trans (le_max_right _ _)))
  · have hk' : k = k₄ + (k - k₄) := by omega
    have h := hMs (k - k₄)
    dsimp [e_shift] at h
    have hadd : ((k - k₄ : ℕ) : ℝ) + ((k₄ : ℝ) + γ) = (k : ℝ) + γ := by
      have := congrArg (Nat.cast (R := ℝ)) hk'; push_cast at this; linarith
    rw [← hk', hadd] at h
    exact h.trans (div_le_div_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) _))

private lemma hilbert_nonlinear_moments [IsProbabilityMeasure μ]
    {F : E → E} {xStar : E} {κ L C c_η γ α : ℝ}
    (hκ : 0 < κ) (hL : 0 ≤ L) (hC : 0 ≤ C) (hc_η : 0 < c_η)
    (hγ : 1 ≤ γ) (hα0 : 0 < α) (hα1 : α < 1)
    (hF_mono : ∀ v, κ * ‖v - xStar‖ ^ 2 ≤ ⟪F v, v - xStar⟫_ℝ)
    (hF_lip : ∀ v, ‖F v‖ ≤ L * ‖v - xStar‖)
    (hFc : Continuous F)
    {ξ : ℕ → Ω → E} (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_bd : ∀ k, ∀ᵐ ω ∂μ, ‖ξ k ω‖ ≤ C)
    (x₀ : E) :
    let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    (∀ k, StronglyMeasurable[ℱ k] (x k) ∧ MemLp (x k) 2 μ ∧ MemLp (x k) 4 μ) ∧
    (∃ M₂ ≥ 0, ∀ k, ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ ≤ M₂ / ((k : ℝ) + γ) ^ α) ∧
    (∃ M₄ ≥ 0, ∀ k, ∫ ω, ‖x k ω - xStar‖ ^ 4 ∂μ ≤ M₄ / ((k : ℝ) + γ) ^ (2 * α)) := by
  let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  by_cases hsub : Subsingleton E
  · refine ⟨fun k ↦ ⟨?_,
      (memLp_const 0).ae_eq (ae_of_all _ fun _ ↦ Subsingleton.elim _ _),
      (memLp_const 0).ae_eq (ae_of_all _ fun _ ↦ Subsingleton.elim _ _)⟩,
      ⟨0, le_rfl, fun k ↦ ?_⟩, ⟨0, le_rfl, fun k ↦ ?_⟩⟩
    · have heq : robbinsMonro F η ξ (fun _ ↦ x₀) k = fun _ ↦ xStar :=
        funext fun _ ↦ Subsingleton.elim _ _
      exact heq ▸ stronglyMeasurable_const
    · have h0 : ∀ ω, ‖x k ω - xStar‖ ^ 2 = 0 := fun ω ↦ by
        rw [Subsingleton.elim (x k ω) xStar, sub_self, norm_zero, zero_pow two_ne_zero]
      rw [integral_congr_ae (ae_of_all _ h0), integral_zero, zero_div]
    · have h0 : ∀ ω, ‖x k ω - xStar‖ ^ 4 = 0 := fun ω ↦ by
        rw [Subsingleton.elim (x k ω) xStar, sub_self, norm_zero, zero_pow (by norm_num)]
      rw [integral_congr_ae (ae_of_all _ h0), integral_zero, zero_div]
  have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
  have hκL : κ ≤ L := by
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    have hm := hF_mono (xStar + e)
    have hl := hF_lip (xStar + e)
    simp only [add_sub_cancel_left] at hm hl
    exact le_of_mul_le_mul_right
      (by nlinarith [real_inner_le_norm (F (xStar + e)) e, norm_nonneg e] :
        κ * ‖e‖ ^ 2 ≤ L * ‖e‖ ^ 2)
      (sq_pos_of_pos (norm_pos_iff.mpr he))
  have hη_nn : ∀ k, 0 ≤ η k := fun k ↦
    div_nonneg hc_η.le (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) _)
  have hξ_lp : ∀ k p, MemLp (ξ k) p μ := fun k p ↦
    (memLp_const C).of_le ((hξ_m k).mono (ℱ.le (k + 1))).aestronglyMeasurable (by
      filter_upwards [hξ_bd k] with ω hω; rwa [Real.norm_of_nonneg hC])
  have hreg : ∀ n, StronglyMeasurable[ℱ n] (x n) ∧ MemLp (x n) 2 μ ∧ MemLp (x n) 4 μ := by
    intro n
    induction n with
    | zero => exact ⟨stronglyMeasurable_const, memLp_const x₀, memLp_const x₀⟩
    | succ n ih =>
      have hx' : StronglyMeasurable[ℱ (n + 1)] (x n) := ih.1.mono (ℱ.mono n.le_succ)
      have hm : StronglyMeasurable[ℱ (n + 1)] (x (n + 1)) :=
        hx'.sub (((hFc.comp_stronglyMeasurable hx').add (hξ_m n)).const_smul (η n))
      have hF2 : MemLp (fun ω ↦ F (x n ω)) 2 μ :=
        ((ih.2.1.sub (memLp_const xStar)).norm.const_mul L).of_le
          (hFc.comp_stronglyMeasurable (ih.1.mono (ℱ.le n))).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg hL (norm_nonneg _))]; exact hF_lip _)
      have hF4 : MemLp (fun ω ↦ F (x n ω)) 4 μ :=
        ((ih.2.2.sub (memLp_const xStar)).norm.const_mul L).of_le
          (hFc.comp_stronglyMeasurable (ih.1.mono (ℱ.le n))).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg hL (norm_nonneg _))]; exact hF_lip _)
      refine ⟨hm, (ih.2.1.sub ((hF2.add (hξ_lp n 2)).const_smul (η n))).ae_eq
        (ae_of_all _ fun ω ↦ (robbinsMonro_succ F η ξ _ n ω).symm),
        (ih.2.2.sub ((hF4.add (hξ_lp n 4)).const_smul (η n))).ae_eq
        (ae_of_all _ fun ω ↦ (robbinsMonro_succ F η ξ _ n ω).symm)⟩
  have hL2_rec : ∀ k, ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
      (1 - 2 * κ * η k + L ^ 2 * η k ^ 2) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ + C ^ 2 * η k ^ 2 := by
    intro k
    let u : Ω → E := fun ω ↦ x k ω - xStar - η k • F (x k ω)
    have hpt : ∀ ω, ‖x (k + 1) ω - xStar‖ ^ 2 =
        ‖u ω‖ ^ 2 - 2 * η k * ⟪u ω, ξ k ω⟫_ℝ + η k ^ 2 * ‖ξ k ω‖ ^ 2 := fun ω ↦ by
      have : x (k + 1) ω - xStar = u ω - η k • ξ k ω := by
        dsimp [u, x]; rw [robbinsMonro_succ, smul_add]; abel
      rw [this, norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (hη_nn k), mul_pow]; ring
    have hF2 : MemLp (fun ω ↦ F (x k ω)) 2 μ :=
      (((hreg k).2.1.sub (memLp_const xStar)).norm.const_mul L).of_le
        (hFc.comp_stronglyMeasurable ((hreg k).1.mono (ℱ.le k))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg hL (norm_nonneg _))]; exact hF_lip _)
    have hu_m : StronglyMeasurable[ℱ k] u :=
      ((hreg k).1.sub stronglyMeasurable_const).sub
        ((hFc.comp_stronglyMeasurable (hreg k).1).const_smul (η k))
    have hu_lp : MemLp u 2 μ :=
      ((hreg k).2.1.sub (memLp_const xStar)).sub (hF2.const_smul (η k))
    have hin_zero : ∫ ω, ⟪u ω, ξ k ω⟫_ℝ ∂μ = 0 := by
      rw [← integral_condExp (ℱ.le k)]
      exact integral_eq_zero_of_ae (condExp_inner_zero_nl hu_m hu_lp (hξ_lp k 2) (hξ_zero k))
    have hin_int : Integrable (fun ω ↦ ⟪u ω, ξ k ω⟫_ℝ) μ := by
      refine (hu_lp.norm.integrable_sq.add (hξ_lp k 2).norm.integrable_sq).mono'
        (hu_lp.aestronglyMeasurable.inner (hξ_lp k 2).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      change |⟪u ω, ξ k ω⟫_ℝ| ≤ ‖u ω‖ ^ 2 + ‖ξ k ω‖ ^ 2
      exact (abs_real_inner_le_norm _ _).trans
        (by nlinarith [sq_nonneg (‖u ω‖ - ‖ξ k ω‖), norm_nonneg (u ω), norm_nonneg (ξ k ω)])
    have hiu : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ := hu_lp.norm.integrable_sq
    have hiξ : Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ := (hξ_lp k 2).norm.integrable_sq
    have hxi_bd : ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ ≤ C ^ 2 := by
      calc ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ ≤ ∫ _, C ^ 2 ∂μ := integral_mono_ae hiξ (integrable_const _) (by
            filter_upwards [hξ_bd k] with ω hω
            exact (sq_le_sq₀ (norm_nonneg _) hC).mpr hω)
        _ = C ^ 2 := by simp
    have hu_bd : ∀ ω, ‖u ω‖ ^ 2 ≤ (1 - 2 * κ * η k + L ^ 2 * η k ^ 2) * ‖x k ω - xStar‖ ^ 2 := by
      intro ω; dsimp [u]
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
        Real.norm_of_nonneg (hη_nn k), mul_pow]
      have hFsq : ‖F (x k ω)‖ ^ 2 ≤ L ^ 2 * ‖x k ω - xStar‖ ^ 2 := by
        have := (sq_le_sq₀ (norm_nonneg (F (x k ω)))
          (mul_nonneg hL (norm_nonneg (x k ω - xStar)))).mpr (hF_lip (x k ω))
        rwa [mul_pow] at this
      nlinarith [hF_mono (x k ω), hη_nn k, sq_nonneg (η k)]
    have heq_int : ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ =
        ∫ ω, ‖u ω‖ ^ 2 ∂μ + η k ^ 2 * ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ := by
      have h1 : (fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2) =
          fun ω ↦ (‖u ω‖ ^ 2 - 2 * η k * ⟪u ω, ξ k ω⟫_ℝ) + η k ^ 2 * ‖ξ k ω‖ ^ 2 := by
        ext ω; exact hpt ω
      rw [h1, integral_add (f := fun ω ↦ ‖u ω‖ ^ 2 - 2 * η k * ⟪u ω, ξ k ω⟫_ℝ)
          (hiu.sub (hin_int.const_mul _)) (hiξ.const_mul _),
        integral_sub (f := fun ω ↦ ‖u ω‖ ^ 2) (g := fun ω ↦ 2 * η k * ⟪u ω, ξ k ω⟫_ℝ)
          hiu (hin_int.const_mul _), integral_const_mul, integral_const_mul, hin_zero]
      ring
    rw [heq_int]
    have hix := ((hreg k).2.1.sub (memLp_const xStar)).norm.integrable_sq
    have hiu_int : ∫ ω, ‖u ω‖ ^ 2 ∂μ ≤
        (1 - 2 * κ * η k + L ^ 2 * η k ^ 2) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ := by
      calc ∫ ω, ‖u ω‖ ^ 2 ∂μ ≤
            ∫ ω, (1 - 2 * κ * η k + L ^ 2 * η k ^ 2) * ‖x k ω - xStar‖ ^ 2 ∂μ :=
            integral_mono hiu (hix.const_mul _) hu_bd
        _ = _ := integral_const_mul _ _
    nlinarith [hiu_int, hxi_bd, sq_nonneg (η k)]
  have hα_tend : Tendsto (fun k : ℕ ↦ η k) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ ↦ ((k : ℝ) + γ) ^ (-α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα0).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hmul : Tendsto (fun k : ℕ ↦ c_η * ((k : ℝ) + γ) ^ (-α)) atTop (𝓝 0) := by
      simpa using ht.const_mul c_η
    exact hmul.congr fun k ↦ by
      dsimp [η]; rw [Real.rpow_neg (by linarith [Nat.cast_nonneg (α := ℝ) k]), div_eq_mul_inv]
  obtain ⟨k₂, hk₂⟩ := Filter.eventually_atTop.mp
    (hα_tend.eventually (ge_mem_nhds (by positivity : 0 < κ / (L ^ 2 + 1))))
  have hM₂_ex : ∃ M₂ ≥ 0, ∀ k, ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ ≤ M₂ / ((k : ℝ) + γ) ^ α := by
    let e2 : ℕ → ℝ := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ
    have he2_nn : ∀ k, 0 ≤ e2 k := fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have htail : ∀ k ≥ k₂, e2 (k + 1) ≤
        (1 - (κ * c_η) / ((k : ℝ) + γ) ^ α) * e2 k +
          (C ^ 2 * c_η ^ 2) / ((k : ℝ) + γ) ^ (α + α) := by
      intro k hk
      have hηk : L ^ 2 * η k ≤ κ := by
        calc L ^ 2 * η k ≤ (L ^ 2 + 1) * (κ / (L ^ 2 + 1)) :=
              mul_le_mul (by linarith) (hk₂ k hk) (hη_nn k) (by positivity)
          _ = κ := by field_simp [(show L ^ 2 + 1 ≠ 0 by positivity)]
      have hrate : 1 - 2 * κ * η k + L ^ 2 * η k ^ 2 ≤ 1 - κ * η k := by nlinarith [hη_nn k, hηk]
      have hpow2 : η k ^ 2 = c_η ^ 2 / ((k : ℝ) + γ) ^ (α + α) := by
        dsimp [η]
        have ht : 0 < (k : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) k]
        rw [div_pow, sq (((k : ℝ) + γ) ^ α), ← Real.rpow_add ht]
      have heq_b : κ * η k = (κ * c_η) / ((k : ℝ) + γ) ^ α := by dsimp [η]; ring
      have h1' : e2 (k + 1) ≤ (1 - 2 * κ * η k + L ^ 2 * η k ^ 2) * e2 k + C ^ 2 * η k ^ 2 :=
        hL2_rec k
      have h2' : (1 - 2 * κ * η k + L ^ 2 * η k ^ 2) * e2 k ≤ (1 - κ * η k) * e2 k :=
        mul_le_mul_of_nonneg_right hrate (he2_nn k)
      rw [heq_b] at h2'
      rw [show C ^ 2 * η k ^ 2 = (C ^ 2 * c_η ^ 2) / ((k : ℝ) + γ) ^ (α + α) by rw [hpow2]; ring]
        at h1'
      linarith
    let e_shift : ℕ → ℝ := fun j ↦ e2 (k₂ + j)
    obtain ⟨Ms, hMs_nn, hMs⟩ := polyak_step_recurrence'
      (e := e_shift) (γ := (k₂ : ℝ) + γ) (α := α) (β := κ * c_η) (p := α) (C_r := C ^ 2 * c_η ^ 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) k₂]) hα0 hα1 (mul_pos hκ hc_η) hα0 (by positivity)
      (fun j ↦ he2_nn _) (fun j ↦ by
        have h := htail (k₂ + j) (by omega)
        have hadd : ((k₂ + j : ℕ) : ℝ) + γ = (j : ℝ) + ((k₂ : ℝ) + γ) := by push_cast; ring
        have hadd1 : (k₂ + (j + 1) : ℕ) = (k₂ + j) + 1 := by omega
        dsimp [e_shift]; rw [hadd1, ← hadd]; exact h)
    let M_pre := (Finset.range (k₂ + 1)).sup' Finset.nonempty_range_add_one
      fun k ↦ e2 k * ((k : ℝ) + γ) ^ α
    refine ⟨max Ms (max M_pre 0), hMs_nn.trans (le_max_left _ _), fun k ↦ ?_⟩
    by_cases hk : k ≤ k₂
    · have hpos : 0 < ((k : ℝ) + γ) ^ α :=
        Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) α
      have hsup : e2 k * ((k : ℝ) + γ) ^ α ≤ M_pre :=
        Finset.le_sup' (f := fun j ↦ e2 j * ((j : ℝ) + γ) ^ α) (mem_range.mpr (by omega))
      exact (le_div_iff₀ hpos).mpr (hsup.trans ((le_max_left _ _).trans (le_max_right _ _)))
    · have hk' : k = k₂ + (k - k₂) := by omega
      have h := hMs (k - k₂)
      dsimp [e_shift] at h
      have hadd : ((k - k₂ : ℕ) : ℝ) + ((k₂ : ℝ) + γ) = (k : ℝ) + γ := by
        have := congrArg (Nat.cast (R := ℝ)) hk'; push_cast at this; linarith
      rw [← hk', hadd] at h
      exact h.trans (div_le_div_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) _))
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := hM₂_ex
  have hM₄_ex := hilbert_nonlinear_quartic hκ hL hC hc_η hγ hα0 hα1 hκL hF_mono hF_lip hFc
    hξ_m hξ_zero hξ_bd x₀ hreg hM₂_nn hM₂
  exact ⟨hreg, ⟨M₂, hM₂_nn, hM₂⟩, hM₄_ex⟩

private lemma rpow_neg_sum_tel {q γ : ℝ} {n : ℕ} (hγ : 1 ≤ γ) (hq0 : 0 < q) (hq1 : q < 1)
    (hn : 1 ≤ n) :
    ∑ k ∈ Ico 1 n, ((k : ℝ) + γ) ^ (q - 1) ≤ (1 / q) * ((n : ℝ) + γ) ^ q := by
  have hstep : ∀ k : ℕ, 1 ≤ k → q * ((k : ℝ) + γ) ^ (q - 1) ≤
      ((k : ℝ) + γ) ^ q - ((k : ℝ) + γ - 1) ^ q := fun k hk ↦ by
    have ht : 0 < (k : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1_sub : 0 ≤ 1 - 1 / ((k : ℝ) + γ) :=
      sub_nonneg.mpr ((div_le_one ht).mpr (by linarith [hγ, Nat.cast_nonneg (α := ℝ) k]))
    have hratio : ((k : ℝ) + γ - 1) / ((k : ℝ) + γ) = 1 - 1 / ((k : ℝ) + γ) := by
      field_simp [ht.ne']
    have hg := Real.geom_mean_le_arith_mean2_weighted hq0.le (sub_nonneg.mpr hq1.le)
      h1_sub zero_le_one (add_sub_cancel q 1)
    simp only [Real.one_rpow, mul_one] at hg
    have hmul := mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg ht.le q)
    rw [← Real.mul_rpow h1_sub ht.le, ← hratio, div_mul_cancel₀ _ ht.ne'] at hmul
    have hpow : 1 / ((k : ℝ) + γ) * ((k : ℝ) + γ) ^ q = ((k : ℝ) + γ) ^ (q - 1) := by
      rw [one_div, inv_mul_eq_div, ← Real.rpow_sub_one ht.ne']
    rw [hratio, show (q * (1 - 1 / ((k : ℝ) + γ)) + (1 - q)) * ((k : ℝ) + γ) ^ q =
      ((k : ℝ) + γ) ^ q - q * (1 / ((k : ℝ) + γ) * ((k : ℝ) + γ) ^ q) by ring, hpow] at hmul
    linarith only [hmul]
  have htel : ∑ k ∈ Ico 1 n, (((k : ℝ) + γ) ^ q - ((k : ℝ) + γ - 1) ^ q) =
      (((n - 1 : ℕ) : ℝ) + γ) ^ q - γ ^ q := by
    clear hstep
    induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m =>
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), ih (by omega)]
        push_cast; ring
  have hle_sum : ∑ k ∈ Finset.Ico 1 n, q * ((k : ℝ) + γ) ^ (q - 1) ≤
      ∑ k ∈ Finset.Ico 1 n, (((k : ℝ) + γ) ^ q - ((k : ℝ) + γ - 1) ^ q) :=
    Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_Ico.mp hk).1
  rw [← mul_sum, htel] at hle_sum
  have hle_n : (((n - 1 : ℕ) : ℝ) + γ) ^ q ≤ ((n : ℝ) + γ) ^ q :=
    Real.rpow_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (n - 1)])
      (by have : ((n - 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n 1); linarith) hq0.le
  have hγ_nn : 0 ≤ γ ^ q := Real.rpow_nonneg (by linarith) _
  rw [one_div, inv_mul_eq_div]
  exact (le_div_iff₀' hq0).mpr (by linarith)

omit [CompleteSpace E] in
private lemma hilbert_abel_remainder_L2
    {z : ℕ → Ω → E} {c_η γ α M : ℝ}
    (hz_lp : ∀ k, MemLp (z k) 2 μ)
    (hc_η : 0 < c_η) (hγ : 1 ≤ γ) (hα0 : 0 < α) (hα1 : α < 1) (hM : 0 ≤ M)
    (hz_bd : ∀ k, ∫ ω, ‖z k ω‖ ^ 2 ∂μ ≤ M / ((k : ℝ) + γ) ^ α) :
    let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
    let T : ℕ → Ω → E := fun n ω ↦
      (Real.sqrt (n : ℝ))⁻¹ • ∑ k ∈ range n, (η k)⁻¹ • (z k ω - z (k + 1) ω)
    Tendsto (fun n ↦ ∫ ω, ‖T n ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  intro η T
  have hnorm_z : ∀ k, Real.sqrt (∫ ω, ‖z k ω‖ ^ 2 ∂μ) ≤
      Real.sqrt M / ((k : ℝ) + γ) ^ (α / 2) := fun k ↦ by
    have ht : 0 ≤ (k : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc Real.sqrt (∫ ω, ‖z k ω‖ ^ 2 ∂μ) ≤ Real.sqrt (M / ((k : ℝ) + γ) ^ α) :=
          Real.sqrt_le_sqrt (hz_bd k)
      _ = Real.sqrt M / Real.sqrt (((k : ℝ) + γ) ^ α) := Real.sqrt_div hM _
      _ = Real.sqrt M / ((k : ℝ) + γ) ^ (α / 2) := by
          congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht]; congr 1; ring
  have hη_inv : ∀ k : ℕ, (η k)⁻¹ = c_η⁻¹ * ((k : ℝ) + γ) ^ α := fun k ↦ by
    dsimp [η]; rw [inv_div, div_eq_mul_inv, mul_comm]
  have habel : ∀ n ≥ 1, ∀ ω, ∑ k ∈ range n, (η k)⁻¹ • (z k ω - z (k + 1) ω) =
      (η 0)⁻¹ • z 0 ω - (η (n - 1))⁻¹ • z n ω +
        ∑ k ∈ Ico 1 n, ((η k)⁻¹ - (η (k - 1))⁻¹) • z k ω := by
    intro n hn ω
    induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp [smul_sub]
      | succ m' =>
        rw [Finset.sum_range_succ, ih (Nat.succ_pos m'),
          Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le m'))]
        simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one, smul_sub, sub_smul]
        abel
  have hdiff_le : ∀ k ≥ 1, 0 ≤ (η k)⁻¹ - (η (k - 1))⁻¹ ∧
      (η k)⁻¹ - (η (k - 1))⁻¹ ≤ c_η⁻¹ * (2 * α) * ((k : ℝ) + γ) ^ (α - 1) := by
    intro k hk
    rw [hη_inv k, hη_inv (k - 1)]
    have hk1 : ((k - 1 : ℕ) : ℝ) + γ = (k : ℝ) + γ - 1 := by
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk
      linarith
    rw [hk1]
    have ht1 : 0 < (k : ℝ) + γ - 1 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have ht : 0 < (k : ℝ) + γ := by linarith
    have hnn : 0 ≤ ((k : ℝ) + γ) ^ α - ((k : ℝ) + γ - 1) ^ α :=
      sub_nonneg.mpr (Real.rpow_le_rpow ht1.le (by linarith) hα0.le)
    refine ⟨by nlinarith [inv_nonneg.mpr hc_η.le], ?_⟩
    have hconc : ((k : ℝ) + γ) ^ α - ((k : ℝ) + γ - 1) ^ α ≤
        α * ((k : ℝ) + γ - 1) ^ (α - 1) := by
      have hratio : ((k : ℝ) + γ) / ((k : ℝ) + γ - 1) = 1 + 1 / ((k : ℝ) + γ - 1) := by
        field_simp [ht1.ne']; ring
      have hg := Real.geom_mean_le_arith_mean2_weighted hα0.le (sub_nonneg.mpr hα1.le)
        (by positivity : 0 ≤ 1 + 1 / ((k : ℝ) + γ - 1)) zero_le_one (add_sub_cancel α 1)
      simp only [Real.one_rpow, mul_one] at hg
      have hmul := mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg ht1.le α)
      rw [← Real.mul_rpow (by positivity) ht1.le, ← hratio, div_mul_cancel₀ _ ht1.ne'] at hmul
      have hpow : 1 / ((k : ℝ) + γ - 1) * ((k : ℝ) + γ - 1) ^ α = ((k : ℝ) + γ - 1) ^ (α - 1) := by
        rw [one_div, inv_mul_eq_div, ← Real.rpow_sub_one ht1.ne']
      have hlin_eq : (α * (1 + 1 / ((k : ℝ) + γ - 1)) + (1 - α)) * ((k : ℝ) + γ - 1) ^ α =
          ((k : ℝ) + γ - 1) ^ α + α * ((k : ℝ) + γ - 1) ^ (α - 1) := by
        rw [← hpow]; ring
      rw [hratio, hlin_eq] at hmul
      linarith
    have hcmp : ((k : ℝ) + γ - 1) ^ (α - 1) ≤ 2 * ((k : ℝ) + γ) ^ (α - 1) := by
      have hhalf : ((k : ℝ) + γ) / 2 ≤ (k : ℝ) + γ - 1 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith : α - 1 ≤ 0)
      rw [Real.div_rpow ht.le (by norm_num)] at h1
      have h2le : (2 : ℝ)⁻¹ ≤ (2 : ℝ) ^ (α - 1) := by
        calc (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ (α - 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hdiv : ((k : ℝ) + γ) ^ (α - 1) / (2 : ℝ) ^ (α - 1) ≤ 2 * ((k : ℝ) + γ) ^ (α - 1) := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
        have := mul_le_mul_of_nonneg_left h2le (Real.rpow_nonneg ht.le (α - 1))
        nlinarith [Real.rpow_nonneg ht.le (α - 1)]
      exact h1.trans hdiv
    calc c_η⁻¹ * ((k : ℝ) + γ) ^ α - c_η⁻¹ * ((k : ℝ) + γ - 1) ^ α
        = c_η⁻¹ * (((k : ℝ) + γ) ^ α - ((k : ℝ) + γ - 1) ^ α) := by ring
      _ ≤ c_η⁻¹ * (α * ((k : ℝ) + γ - 1) ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left hconc (inv_nonneg.mpr hc_η.le)
      _ ≤ c_η⁻¹ * (α * (2 * ((k : ℝ) + γ) ^ (α - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcmp hα0.le) (inv_nonneg.mpr hc_η.le)
      _ = c_η⁻¹ * (2 * α) * ((k : ℝ) + γ) ^ (α - 1) := by ring
  have hsqrt_tend : Tendsto (fun n : ℕ ↦ Real.sqrt (∫ ω, ‖T n ω‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
    have hbd : ∀ n ≥ 1, Real.sqrt (∫ ω, ‖T n ω‖ ^ 2 ∂μ) ≤
        c_η⁻¹ * Real.sqrt M * (γ ^ (α / 2) + (2 + 4 / α) * ((n : ℝ) + γ) ^ (α / 2)) /
          Real.sqrt (n : ℝ) := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hsr_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hT_eq : ∫ ω, ‖T n ω‖ ^ 2 ∂μ = (n : ℝ)⁻¹ *
          ∫ ω, ‖∑ k ∈ range n, (η k)⁻¹ • (z k ω - z (k + 1) ω)‖ ^ 2 ∂μ := by
        have h1 : (fun ω ↦ ‖T n ω‖ ^ 2) = fun ω ↦
            (n : ℝ)⁻¹ * ‖∑ k ∈ range n, (η k)⁻¹ • (z k ω - z (k + 1) ω)‖ ^ 2 := by
          ext ω; dsimp [T]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsr_pos.le), mul_pow,
            inv_pow, Real.sq_sqrt hn_pos.le]
        rw [h1, integral_const_mul]
      rw [hT_eq, Real.sqrt_mul (inv_nonneg.mpr hn_pos.le), Real.sqrt_inv, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ hsr_pos.le
      have heq_s : ∀ ω, ∑ k ∈ range n, (η k)⁻¹ • (z k ω - z (k + 1) ω) =
          (η 0)⁻¹ • z 0 ω + (-(η (n - 1))⁻¹) • z n ω +
            ∑ k ∈ Ico 1 n, ((η k)⁻¹ - (η (k - 1))⁻¹) • z k ω := fun ω ↦ by
        rw [habel n hn ω]; simp [neg_smul, sub_eq_add_neg]
      simp_rw [heq_s]
      have htri1 := l2_norm_add_le
        (((hz_lp 0).const_smul (η 0)⁻¹).add ((hz_lp n).const_smul (-(η (n - 1))⁻¹)))
        (memLp_finsetSum (Ico 1 n) fun k _ ↦ (hz_lp k).const_smul ((η k)⁻¹ - (η (k - 1))⁻¹))
      have htri2 := l2_norm_add_le
        ((hz_lp 0).const_smul (η 0)⁻¹) ((hz_lp n).const_smul (-(η (n - 1))⁻¹))
      have htri3 := l2_norm_sum_le (Ico 1 n) (fun k ω ↦ ((η k)⁻¹ - (η (k - 1))⁻¹) • z k ω)
        fun k _ ↦ (hz_lp k).const_smul _
      have hscale : ∀ (a : ℝ) (g : Ω → E),
          Real.sqrt (∫ ω, ‖a • g ω‖ ^ 2 ∂μ) = |a| * Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ) := fun a g ↦ by
        have h1 : (fun ω ↦ ‖a • g ω‖ ^ 2) = fun ω ↦ a ^ 2 * ‖g ω‖ ^ 2 := by
          ext ω; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [h1, integral_const_mul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
      have ht0 : Real.sqrt (∫ ω, ‖(η 0)⁻¹ • z 0 ω‖ ^ 2 ∂μ) ≤
          c_η⁻¹ * Real.sqrt M * γ ^ (α / 2) := by
        rw [hscale, hη_inv 0, abs_of_nonneg (by positivity)]
        have h0 := hnorm_z 0
        simp only [Nat.cast_zero, zero_add] at h0 ⊢
        calc c_η⁻¹ * γ ^ α * Real.sqrt (∫ ω, ‖z 0 ω‖ ^ 2 ∂μ)
            ≤ c_η⁻¹ * γ ^ α * (Real.sqrt M / γ ^ (α / 2)) :=
              mul_le_mul_of_nonneg_left h0 (by positivity)
          _ = c_η⁻¹ * Real.sqrt M * (γ ^ α / γ ^ (α / 2)) := by ring
          _ = c_η⁻¹ * Real.sqrt M * γ ^ (α / 2) := by
              congr 1; rw [← Real.rpow_sub (by linarith : 0 < γ)]; congr 1; ring
      have htn : Real.sqrt (∫ ω, ‖(-(η (n - 1))⁻¹) • z n ω‖ ^ 2 ∂μ) ≤
          c_η⁻¹ * Real.sqrt M * (2 * ((n : ℝ) + γ) ^ (α / 2)) := by
        rw [hscale, abs_neg, hη_inv (n - 1), abs_of_nonneg (by positivity)]
        have hle_n : (((n - 1 : ℕ) : ℝ) + γ) ^ α ≤ ((n : ℝ) + γ) ^ α :=
          Real.rpow_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (n - 1)])
            (by have : ((n - 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n 1); linarith) hα0.le
        have ht_pos : 0 < (n : ℝ) + γ := by linarith
        calc c_η⁻¹ * (((n - 1 : ℕ) : ℝ) + γ) ^ α * Real.sqrt (∫ ω, ‖z n ω‖ ^ 2 ∂μ)
            ≤ c_η⁻¹ * ((n : ℝ) + γ) ^ α * (Real.sqrt M / ((n : ℝ) + γ) ^ (α / 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hle_n (inv_nonneg.mpr hc_η.le)) (hnorm_z n)
                (Real.sqrt_nonneg _) (by positivity)
          _ = c_η⁻¹ * Real.sqrt M * (((n : ℝ) + γ) ^ α / ((n : ℝ) + γ) ^ (α / 2)) := by ring
          _ = c_η⁻¹ * Real.sqrt M * ((n : ℝ) + γ) ^ (α / 2) := by
              congr 1; rw [← Real.rpow_sub ht_pos]; congr 1; ring
          _ ≤ c_η⁻¹ * Real.sqrt M * (2 * ((n : ℝ) + γ) ^ (α / 2)) := by
              have hnn : 0 ≤ c_η⁻¹ * Real.sqrt M * ((n : ℝ) + γ) ^ (α / 2) := by positivity
              linarith only [hnn]
      have hmid : ∑ k ∈ Finset.Ico 1 n,
          Real.sqrt (∫ ω, ‖((η k)⁻¹ - (η (k - 1))⁻¹) • z k ω‖ ^ 2 ∂μ) ≤
          c_η⁻¹ * Real.sqrt M * (4 / α * ((n : ℝ) + γ) ^ (α / 2)) := by
        have hterm : ∀ k ∈ Finset.Ico 1 n,
            Real.sqrt (∫ ω, ‖((η k)⁻¹ - (η (k - 1))⁻¹) • z k ω‖ ^ 2 ∂μ) ≤
              c_η⁻¹ * Real.sqrt M * (2 * ((k : ℝ) + γ) ^ (α / 2 - 1)) := fun k hk ↦ by
          obtain ⟨hd0, hd_le⟩ := hdiff_le k (Finset.mem_Ico.mp hk).1
          rw [hscale, abs_of_nonneg hd0]
          have ht_pos : 0 < (k : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) k]
          calc ((η k)⁻¹ - (η (k - 1))⁻¹) * Real.sqrt (∫ ω, ‖z k ω‖ ^ 2 ∂μ)
              ≤ (c_η⁻¹ * (2 * α * ((k : ℝ) + γ) ^ (α - 1))) *
                  (Real.sqrt M / ((k : ℝ) + γ) ^ (α / 2)) :=
                mul_le_mul (by linarith only [hd_le]) (hnorm_z k) (Real.sqrt_nonneg _)
                  (by positivity)
            _ = c_η⁻¹ * Real.sqrt M *
                  (2 * α * (((k : ℝ) + γ) ^ (α - 1) / ((k : ℝ) + γ) ^ (α / 2))) := by ring
            _ = c_η⁻¹ * Real.sqrt M * (2 * α * ((k : ℝ) + γ) ^ (α / 2 - 1)) := by
                congr 3; rw [← Real.rpow_sub ht_pos]; congr 1; ring
            _ ≤ c_η⁻¹ * Real.sqrt M * (2 * ((k : ℝ) + γ) ^ (α / 2 - 1)) := by
                have hfac : 0 ≤ c_η⁻¹ * Real.sqrt M * (2 * ((k : ℝ) + γ) ^ (α / 2 - 1)) := by
                  positivity
                calc c_η⁻¹ * Real.sqrt M * (2 * α * ((k : ℝ) + γ) ^ (α / 2 - 1))
                    = α * (c_η⁻¹ * Real.sqrt M * (2 * ((k : ℝ) + γ) ^ (α / 2 - 1))) := by ring
                  _ ≤ 1 * (c_η⁻¹ * Real.sqrt M * (2 * ((k : ℝ) + γ) ^ (α / 2 - 1))) :=
                      mul_le_mul_of_nonneg_right hα1.le hfac
                  _ = _ := one_mul _
        have hsum_rpow : ∑ k ∈ Finset.Ico 1 n, ((k : ℝ) + γ) ^ (α / 2 - 1) ≤
            (2 / α) * ((n : ℝ) + γ) ^ (α / 2) := by
          have := rpow_neg_sum_tel (q := α / 2) hγ (by linarith) (by linarith) hn
          rwa [show 1 / (α / 2) = 2 / α by field_simp [hα0.ne']] at this
        calc ∑ k ∈ Finset.Ico 1 n, Real.sqrt (∫ ω, ‖((η k)⁻¹ - (η (k - 1))⁻¹) • z k ω‖ ^ 2 ∂μ)
            ≤ ∑ k ∈ Finset.Ico 1 n, c_η⁻¹ * Real.sqrt M * (2 * ((k : ℝ) + γ) ^ (α / 2 - 1)) :=
              sum_le_sum hterm
          _ = c_η⁻¹ * Real.sqrt M * (2 * ∑ k ∈ Finset.Ico 1 n, ((k : ℝ) + γ) ^ (α / 2 - 1)) := by
              rw [← mul_sum, ← mul_sum]
          _ ≤ c_η⁻¹ * Real.sqrt M * (4 / α * ((n : ℝ) + γ) ^ (α / 2)) := by
              have hmul := mul_le_mul_of_nonneg_left hsum_rpow
                (mul_nonneg (mul_nonneg (inv_nonneg.mpr hc_η.le) (Real.sqrt_nonneg M))
                  (by norm_num : (0 : ℝ) ≤ 2))
              calc c_η⁻¹ * Real.sqrt M * (2 * ∑ k ∈ Finset.Ico 1 n, ((k : ℝ) + γ) ^ (α / 2 - 1))
                  = c_η⁻¹ * Real.sqrt M * 2 *
                      ∑ k ∈ Finset.Ico 1 n, ((k : ℝ) + γ) ^ (α / 2 - 1) := by ring
                _ ≤ c_η⁻¹ * Real.sqrt M * 2 * ((2 / α) * ((n : ℝ) + γ) ^ (α / 2)) := hmul
                _ = c_η⁻¹ * Real.sqrt M * (4 / α * ((n : ℝ) + γ) ^ (α / 2)) := by ring
      dsimp only [Pi.add_apply, Pi.smul_apply] at htri1 htri2
      calc Real.sqrt (∫ ω, ‖(η 0)⁻¹ • z 0 ω + (-(η (n - 1))⁻¹) • z n ω +
              ∑ k ∈ Finset.Ico 1 n, ((η k)⁻¹ - (η (k - 1))⁻¹) • z k ω‖ ^ 2 ∂μ)
          ≤ Real.sqrt (∫ ω, ‖(η 0)⁻¹ • z 0 ω + (-(η (n - 1))⁻¹) • z n ω‖ ^ 2 ∂μ) +
              Real.sqrt (∫ ω, ‖∑ k ∈ Finset.Ico 1 n, ((η k)⁻¹ - (η (k - 1))⁻¹) • z k ω‖ ^ 2 ∂μ) :=
            htri1
        _ ≤ Real.sqrt (∫ ω, ‖(η 0)⁻¹ • z 0 ω‖ ^ 2 ∂μ) +
              Real.sqrt (∫ ω, ‖(-(η (n - 1))⁻¹) • z n ω‖ ^ 2 ∂μ) +
              ∑ k ∈ Finset.Ico 1 n,
                Real.sqrt (∫ ω, ‖((η k)⁻¹ - (η (k - 1))⁻¹) • z k ω‖ ^ 2 ∂μ) := by
            linarith only [htri2, htri3]
        _ ≤ c_η⁻¹ * Real.sqrt M * γ ^ (α / 2) +
              c_η⁻¹ * Real.sqrt M * (2 * ((n : ℝ) + γ) ^ (α / 2)) +
              c_η⁻¹ * Real.sqrt M * (4 / α * ((n : ℝ) + γ) ^ (α / 2)) := by
            linarith only [ht0, htn, hmid]
        _ = c_η⁻¹ * Real.sqrt M * (γ ^ (α / 2) + (2 + 4 / α) * ((n : ℝ) + γ) ^ (α / 2)) := by
            ring
    have ht_zero : Tendsto (fun n : ℕ ↦
        c_η⁻¹ * Real.sqrt M * (γ ^ (α / 2) + (2 + 4 / α) * ((n : ℝ) + γ) ^ (α / 2)) /
          Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ γ ^ (α / 2) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
        have htmp := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (γ ^ (α / 2))
        rw [mul_zero] at htmp
        exact htmp.congr fun n ↦ by
          dsimp only [Function.comp_apply]
          rw [Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
      have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + γ) ^ (α / 2) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
        have hbase : Tendsto (fun n : ℕ ↦ (1 + γ) ^ (α / 2) * (n : ℝ) ^ ((α - 1) / 2))
            atTop (𝓝 0) := by
          have htmp := ((tendsto_rpow_neg_atTop (by linarith : 0 < (1 - α) / 2)).comp
            (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((1 + γ) ^ (α / 2))
          rw [mul_zero] at htmp
          exact htmp.congr fun n ↦ by dsimp only [Function.comp_apply]; congr 2; ring
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ hbase
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hn_pos : (0 : ℝ) < n := by linarith
        have hpow : ((n : ℝ) + γ) ^ (α / 2) ≤ (1 + γ) ^ (α / 2) * (n : ℝ) ^ (α / 2) := by
          calc ((n : ℝ) + γ) ^ (α / 2) ≤ ((1 + γ) * (n : ℝ)) ^ (α / 2) :=
                Real.rpow_le_rpow (by linarith) (by nlinarith) (by linarith)
            _ = _ := Real.mul_rpow (by linarith) hn_pos.le
        calc ((n : ℝ) + γ) ^ (α / 2) / Real.sqrt (n : ℝ)
            ≤ (1 + γ) ^ (α / 2) * (n : ℝ) ^ (α / 2) / (n : ℝ) ^ (1 / 2 : ℝ) := by
              rw [Real.sqrt_eq_rpow]
              exact div_le_div_of_nonneg_right hpow (Real.rpow_nonneg hn_pos.le _)
          _ = (1 + γ) ^ (α / 2) * ((n : ℝ) ^ (α / 2) / (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
          _ = (1 + γ) ^ (α / 2) * (n : ℝ) ^ ((α - 1) / 2) := by
              congr 1; rw [← Real.rpow_sub hn_pos]; congr 1; ring
      have hcomb := (h1.add (h2.const_mul (2 + 4 / α))).const_mul (c_η⁻¹ * Real.sqrt M)
      simp only [mul_zero, add_zero] at hcomb
      exact hcomb.congr fun n ↦ by ring
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
      (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact hbd n hn) ht_zero
  simpa using (hsqrt_tend.pow 2).congr fun n ↦
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Hilbert-space nonlinear Polyak–Ruppert remainder decomposition (`L² → 0`).**
Decomposes `√n A(x̄ n - xStar) = S n + R n` where `S n = -(√n)⁻¹ ∑_{k<n} ξ k` has `E‖S n‖² ≤ C²`
and `E‖R n‖² → 0` for stepsizes `η k = c_η / (k + γ)^α` with `1/2 < α < 1`. -/
@[original, nolint taxonomy]
theorem hilbert_nonlinear_remainder_L2 [IsProbabilityMeasure μ]
    {A : E ≃L[ℝ] E} {F : E → E} {xStar : E} {κ L M C c_η γ α : ℝ}
    (hκ : 0 < κ) (hL : 0 ≤ L) (hM : 0 ≤ M) (hC : 0 ≤ C) (hc_η : 0 < c_η)
    (hγ : 1 ≤ γ) (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hF_mono : ∀ v, κ * ‖v - xStar‖ ^ 2 ≤ ⟪F v, v - xStar⟫_ℝ)
    (hF_lip : ∀ v, ‖F v‖ ≤ L * ‖v - xStar‖)
    (hF_hess : ∀ v, ‖F v - A (v - xStar)‖ ≤ M * ‖v - xStar‖ ^ 2)
    (hFc : Continuous F)
    {ξ : ℕ → Ω → E} (hξ_m : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_bd : ∀ k, ∀ᵐ ω ∂μ, ‖ξ k ω‖ ≤ C)
    (x₀ : E) :
    let η : ℕ → ℝ := fun k ↦ c_η / ((k : ℝ) + γ) ^ α
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    let xBar : ℕ → Ω → E := fun n ω ↦ (n : ℝ)⁻¹ • ∑ k ∈ range n, x k ω
    let S : ℕ → Ω → E := fun n ω ↦ -(Real.sqrt (n : ℝ))⁻¹ • ∑ k ∈ range n, ξ k ω
    let R : ℕ → Ω → E := fun n ω ↦ Real.sqrt (n : ℝ) • A (xBar n ω - xStar) - S n ω
    (∀ n, MemLp (S n) 2 μ ∧ MemLp (R n) 2 μ) ∧
      (∀ n, ∫ ω, ‖S n ω‖ ^ 2 ∂μ ≤ C ^ 2) ∧
      Tendsto (fun n ↦ ∫ ω, ‖R n ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hα0 : 0 < α := by linarith
  intro η x xBar S R
  obtain ⟨hreg, ⟨M₂, hM₂_nn, hM₂⟩, ⟨M₄, hM₄_nn, hM₄⟩⟩ := hilbert_nonlinear_moments
    hκ hL hC hc_η hγ hα0 hα_hi hF_mono hF_lip hFc hξ_m hξ_zero hξ_bd x₀
  have hξ_lp : ∀ k, MemLp (ξ k) 2 μ := fun k ↦
    (memLp_const C).of_le ((hξ_m k).mono (ℱ.le (k + 1))).aestronglyMeasurable (by
      filter_upwards [hξ_bd k] with ω hω; rwa [Real.norm_of_nonneg hC])
  have hz_lp : ∀ k, MemLp (fun ω ↦ x k ω - xStar) 2 μ := fun k ↦
    (hreg k).2.1.sub (memLp_const xStar)
  have hS_lp : ∀ n, MemLp (S n) 2 μ := fun n ↦
    (memLp_finsetSum (range n) fun k _ ↦ hξ_lp k).const_smul (-(Real.sqrt (n : ℝ))⁻¹)
  have hxBar_lp : ∀ n, MemLp (fun ω ↦ xBar n ω - xStar) 2 μ := fun n ↦
    ((memLp_finsetSum (range n) fun k _ ↦ (hreg k).2.1).const_smul (n : ℝ)⁻¹).sub
      (memLp_const xStar)
  have hA_lp : ∀ n, MemLp (fun ω ↦ A (xBar n ω - xStar)) 2 μ := fun n ↦
    ((hxBar_lp n).norm.const_mul ‖A.toContinuousLinearMap‖).of_le
      (A.continuous.comp_aestronglyMeasurable (hxBar_lp n).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact A.toContinuousLinearMap.le_opNorm _)
  have hR_lp : ∀ n, MemLp (R n) 2 μ := fun n ↦
    ((hA_lp n).const_smul (Real.sqrt (n : ℝ))).sub (hS_lp n)
  have hS_bd : ∀ n, ∫ ω, ‖S n ω‖ ^ 2 ∂μ ≤ C ^ 2 := fun n ↦ by
    cases n with
    | zero =>
        simp only [S, Nat.cast_zero, Real.sqrt_zero, inv_zero, neg_zero, zero_smul, norm_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
        exact sq_nonneg C
    | succ m =>
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have horth : ∀ k, ∫ ω, ‖∑ j ∈ range k, ξ j ω‖ ^ 2 ∂μ =
          ∑ j ∈ range k, ∫ ω, ‖ξ j ω‖ ^ 2 ∂μ := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ (f := fun j ↦ ∫ ω, ‖ξ j ω‖ ^ 2 ∂μ)]
          have hsum_m : StronglyMeasurable[ℱ k] (fun ω ↦ ∑ j ∈ range k, ξ j ω) :=
            Finset.stronglyMeasurable_fun_sum (range k) fun j hj ↦
              (hξ_m j).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
          have hsum_lp : MemLp (fun ω ↦ ∑ j ∈ range k, ξ j ω) 2 μ :=
            memLp_finsetSum (range k) fun j _ ↦ hξ_lp j
          have hin_zero : ∫ ω, ⟪∑ j ∈ range k, ξ j ω, ξ k ω⟫_ℝ ∂μ = 0 := by
            rw [← integral_condExp (ℱ.le k)]
            exact integral_eq_zero_of_ae
              (condExp_inner_zero_nl hsum_m hsum_lp (hξ_lp k) (hξ_zero k))
          have hin_int : Integrable (fun ω ↦ ⟪∑ j ∈ range k, ξ j ω, ξ k ω⟫_ℝ) μ := by
            refine (hsum_lp.norm.integrable_sq.add (hξ_lp k).norm.integrable_sq).mono'
              (hsum_lp.aestronglyMeasurable.inner (hξ_lp k).aestronglyMeasurable)
              (ae_of_all _ fun ω ↦ by
                rw [Real.norm_eq_abs]
                change |⟪∑ j ∈ range k, ξ j ω, ξ k ω⟫_ℝ| ≤
                  ‖∑ j ∈ range k, ξ j ω‖ ^ 2 + ‖ξ k ω‖ ^ 2
                exact (abs_real_inner_le_norm _ _).trans
                  (by nlinarith [sq_nonneg (‖∑ j ∈ range k, ξ j ω‖ - ‖ξ k ω‖),
                    norm_nonneg (∑ j ∈ range k, ξ j ω), norm_nonneg (ξ k ω)]))
          have hexp : (fun ω ↦ ‖∑ j ∈ range (k + 1), ξ j ω‖ ^ 2) = fun ω ↦
              (‖∑ j ∈ range k, ξ j ω‖ ^ 2 + 2 * ⟪∑ j ∈ range k, ξ j ω, ξ k ω⟫_ℝ) +
                ‖ξ k ω‖ ^ 2 := by
            ext ω; rw [Finset.sum_range_succ, norm_add_sq_real]
          have hi12 : Integrable
              (fun ω ↦ ‖∑ j ∈ range k, ξ j ω‖ ^ 2 + 2 * ⟪∑ j ∈ range k, ξ j ω, ξ k ω⟫_ℝ) μ :=
            hsum_lp.norm.integrable_sq.add (hin_int.const_mul 2)
          rw [hexp, integral_add hi12 (hξ_lp k).norm.integrable_sq,
            integral_add hsum_lp.norm.integrable_sq (hin_int.const_mul 2),
            integral_const_mul, hin_zero, ih]
          ring
      have heq_S : ∫ ω, ‖S (m + 1) ω‖ ^ 2 ∂μ =
          (((m + 1 : ℕ) : ℝ)⁻¹) * ∫ ω, ‖∑ j ∈ range (m + 1), ξ j ω‖ ^ 2 ∂μ := by
        have h1 : (fun ω ↦ ‖S (m + 1) ω‖ ^ 2) =
            fun ω ↦ (((m + 1 : ℕ) : ℝ)⁻¹) * ‖∑ j ∈ range (m + 1), ξ j ω‖ ^ 2 := by
          ext ω; dsimp [S]
          rw [norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
            mul_pow, inv_pow, Real.sq_sqrt hm_pos.le]
        rw [h1, integral_const_mul]
      rw [heq_S, horth (m + 1)]
      have hterm : ∀ j ∈ range (m + 1), ∫ ω, ‖ξ j ω‖ ^ 2 ∂μ ≤ C ^ 2 := fun j _ ↦ by
        calc ∫ ω, ‖ξ j ω‖ ^ 2 ∂μ ≤ ∫ _, C ^ 2 ∂μ :=
              integral_mono_ae (hξ_lp j).norm.integrable_sq (integrable_const _) (by
                filter_upwards [hξ_bd j] with ω hω
                exact (sq_le_sq₀ (norm_nonneg _) hC).mpr hω)
          _ = C ^ 2 := by simp
      calc (((m + 1 : ℕ) : ℝ)⁻¹) * ∑ j ∈ range (m + 1), ∫ ω, ‖ξ j ω‖ ^ 2 ∂μ
          ≤ (((m + 1 : ℕ) : ℝ)⁻¹) * ∑ _ ∈ range (m + 1), C ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_le_sum hterm) (inv_nonneg.mpr hm_pos.le)
        _ = C ^ 2 := by
            simp only [sum_const, card_range, nsmul_eq_mul]
            exact by field_simp [hm_pos.ne']
  let T : ℕ → Ω → E := fun n ω ↦
    (Real.sqrt (n : ℝ))⁻¹ • ∑ k ∈ range n, (η k)⁻¹ • ((x k ω - xStar) - (x (k + 1) ω - xStar))
  let H : ℕ → Ω → E := fun n ω ↦
    -(Real.sqrt (n : ℝ))⁻¹ • ∑ k ∈ range n, (F (x k ω) - A (x k ω - xStar))
  have hR_eq : ∀ n ω, R n ω = T n ω + H n ω := fun n ω ↦ by
    cases n with
    | zero => simp [R, S, T, H, xBar]
    | succ m =>
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hpt : ∀ k : ℕ, A (x k ω - xStar) =
          (η k)⁻¹ • ((x k ω - xStar) - (x (k + 1) ω - xStar)) -
            ξ k ω - (F (x k ω) - A (x k ω - xStar)) := fun k ↦ by
        have hη0 : η k ≠ 0 :=
          (div_pos hc_η (Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) α)).ne'
        have hstep : (x k ω - xStar) - (x (k + 1) ω - xStar) = η k • (F (x k ω) + ξ k ω) := by
          dsimp [x]; rw [robbinsMonro_succ]; abel
        rw [hstep, smul_smul, inv_mul_cancel₀ hη0, one_smul]; abel
      have hsum_x : xBar (m + 1) ω - xStar =
          ((m + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ range (m + 1), (x k ω - xStar) := by
        dsimp [xBar]
        rw [sum_sub_distrib, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_sub, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
      have hsr : Real.sqrt ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹ =
          (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ := by
        have hm1 : ((m + 1 : ℕ) : ℝ) =
            Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
          (Real.mul_self_sqrt hm_pos.le).symm
        conv_lhs => rhs; arg 1; rw [hm1]
        field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
      have hsum_eq : ∑ k ∈ range (m + 1), A (x k ω - xStar) =
          (∑ k ∈ range (m + 1), (η k)⁻¹ • ((x k ω - xStar) - (x (k + 1) ω - xStar))) -
            (∑ k ∈ range (m + 1), ξ k ω) -
            (∑ k ∈ range (m + 1), (F (x k ω) - A (x k ω - xStar))) := by
        calc ∑ k ∈ range (m + 1), A (x k ω - xStar)
            = ∑ k ∈ range (m + 1), ((η k)⁻¹ • ((x k ω - xStar) - (x (k + 1) ω - xStar)) -
                ξ k ω - (F (x k ω) - A (x k ω - xStar))) := sum_congr rfl fun k _ ↦ hpt k
          _ = _ := by rw [sum_sub_distrib, sum_sub_distrib]
      dsimp [R, S, T, H]
      rw [hsum_x, map_smul, map_sum, smul_smul, hsr, hsum_eq, smul_sub, smul_sub,
        neg_smul, neg_smul]
      abel
  have hT_tend : Tendsto (fun n ↦ ∫ ω, ‖T n ω‖ ^ 2 ∂μ) atTop (𝓝 0) :=
    hilbert_abel_remainder_L2 hz_lp hc_η hγ hα0 hα_hi hM₂_nn hM₂
  have hH_lp : ∀ k, MemLp (fun ω ↦ F (x k ω) - A (x k ω - xStar)) 2 μ := fun k ↦ by
    have h4i : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 4) μ := by
      simpa using ((hreg k).2.2.sub (memLp_const xStar)).integrable_norm_rpow
        (by norm_num) (by norm_num)
    have hg_lp : MemLp (fun ω ↦ M * ‖x k ω - xStar‖ ^ 2) 2 μ :=
      (memLp_two_iff_integrable_sq
        ((((hreg k).1.mono (ℱ.le k)).sub stronglyMeasurable_const).norm.pow 2 |>.const_mul M
          |>.aestronglyMeasurable)).mpr
        ((h4i.const_mul (M ^ 2)).congr (ae_of_all _ fun ω ↦ by
          change M ^ 2 * ‖x k ω - xStar‖ ^ 4 = (M * ‖x k ω - xStar‖ ^ 2) ^ 2
          rw [mul_pow, show (‖x k ω - xStar‖ ^ 2) ^ 2 = ‖x k ω - xStar‖ ^ 4 by ring]))
    exact hg_lp.of_le
      (((hFc.comp_stronglyMeasurable ((hreg k).1.mono (ℱ.le k))).sub
        (A.continuous.comp_stronglyMeasurable
          (((hreg k).1.mono (ℱ.le k)).sub stronglyMeasurable_const))).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg hM (sq_nonneg _))]; exact hF_hess _)
  have hH_tend : Tendsto (fun n ↦ ∫ ω, ‖H n ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have hsqrt_H : Tendsto (fun n : ℕ ↦ Real.sqrt (∫ ω, ‖H n ω‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
      have hbase : Tendsto (fun n : ℕ ↦ M * Real.sqrt M₄ *
          (γ ^ (-α) + (1 / (1 - α)) * ((n : ℝ) + γ) ^ (1 - α)) / Real.sqrt (n : ℝ))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ γ ^ (-α) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
          have htmp := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
            (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (γ ^ (-α))
          rw [mul_zero] at htmp
          exact htmp.congr fun n ↦ by
            dsimp only [Function.comp_apply]
            rw [Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
        have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + γ) ^ (1 - α) / Real.sqrt (n : ℝ))
            atTop (𝓝 0) := by
          have hb : Tendsto (fun n : ℕ ↦ (1 + γ) ^ (1 - α) * (n : ℝ) ^ (1 / 2 - α))
              atTop (𝓝 0) := by
            have htmp := ((tendsto_rpow_neg_atTop (by linarith : 0 < α - 1 / 2)).comp
              (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((1 + γ) ^ (1 - α))
            rw [mul_zero] at htmp
            exact htmp.congr fun n ↦ by dsimp only [Function.comp_apply]; congr 2; ring
          refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ hb
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          have hn_pos : (0 : ℝ) < n := by linarith
          have hpow : ((n : ℝ) + γ) ^ (1 - α) ≤ (1 + γ) ^ (1 - α) * (n : ℝ) ^ (1 - α) := by
            calc ((n : ℝ) + γ) ^ (1 - α) ≤ ((1 + γ) * (n : ℝ)) ^ (1 - α) :=
                  Real.rpow_le_rpow (by linarith) (by nlinarith) (by linarith)
              _ = _ := Real.mul_rpow (by linarith) hn_pos.le
          calc ((n : ℝ) + γ) ^ (1 - α) / Real.sqrt (n : ℝ)
              ≤ (1 + γ) ^ (1 - α) * (n : ℝ) ^ (1 - α) / (n : ℝ) ^ (1 / 2 : ℝ) := by
                rw [Real.sqrt_eq_rpow]
                exact div_le_div_of_nonneg_right hpow (Real.rpow_nonneg hn_pos.le _)
            _ = (1 + γ) ^ (1 - α) * ((n : ℝ) ^ (1 - α) / (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
            _ = (1 + γ) ^ (1 - α) * (n : ℝ) ^ (1 / 2 - α) := by
                congr 1; rw [← Real.rpow_sub hn_pos]; congr 1; ring
        have hc := (h1.add (h2.const_mul (1 / (1 - α)))).const_mul (M * Real.sqrt M₄)
        simp only [mul_zero, add_zero] at hc
        exact hc.congr fun n ↦ by ring
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) ?_ hbase
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hsr_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hHeq : ∫ ω, ‖H n ω‖ ^ 2 ∂μ = (n : ℝ)⁻¹ *
          ∫ ω, ‖∑ k ∈ range n, (F (x k ω) - A (x k ω - xStar))‖ ^ 2 ∂μ := by
        have h1 : (fun ω ↦ ‖H n ω‖ ^ 2) = fun ω ↦
            (n : ℝ)⁻¹ * ‖∑ k ∈ range n, (F (x k ω) - A (x k ω - xStar))‖ ^ 2 := by
          ext ω; dsimp [H]
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr hsr_pos.le),
            mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
        rw [h1, integral_const_mul]
      rw [hHeq, Real.sqrt_mul (inv_nonneg.mpr hn_pos.le), Real.sqrt_inv, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ hsr_pos.le
      have htri := l2_norm_sum_le (range n) (fun k ω ↦ F (x k ω) - A (x k ω - xStar))
        fun k _ ↦ hH_lp k
      have hterm : ∀ k ∈ range n,
          Real.sqrt (∫ ω, ‖F (x k ω) - A (x k ω - xStar)‖ ^ 2 ∂μ) ≤
            M * Real.sqrt M₄ * ((k : ℝ) + γ) ^ (-α) := fun k _ ↦ by
        have ht_pos : 0 < (k : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have h4i : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 4) μ := by
          simpa using ((hreg k).2.2.sub (memLp_const xStar)).integrable_norm_rpow
            (by norm_num) (by norm_num)
        have hsq_le : ∫ ω, ‖F (x k ω) - A (x k ω - xStar)‖ ^ 2 ∂μ ≤
            M ^ 2 * ∫ ω, ‖x k ω - xStar‖ ^ 4 ∂μ := by
          calc ∫ ω, ‖F (x k ω) - A (x k ω - xStar)‖ ^ 2 ∂μ
              ≤ ∫ ω, M ^ 2 * ‖x k ω - xStar‖ ^ 4 ∂μ :=
                integral_mono (hH_lp k).norm.integrable_sq (h4i.const_mul _) fun ω ↦ by
                  have h1 := (sq_le_sq₀ (norm_nonneg (F (x k ω) - A (x k ω - xStar)))
                    (mul_nonneg hM (sq_nonneg ‖x k ω - xStar‖))).mpr (hF_hess (x k ω))
                  rw [mul_pow, show (‖x k ω - xStar‖ ^ 2) ^ 2 = ‖x k ω - xStar‖ ^ 4 by ring] at h1
                  exact h1
            _ = _ := integral_const_mul _ _
        calc Real.sqrt (∫ ω, ‖F (x k ω) - A (x k ω - xStar)‖ ^ 2 ∂μ)
            ≤ Real.sqrt (M ^ 2 * (M₄ / ((k : ℝ) + γ) ^ (2 * α))) :=
              Real.sqrt_le_sqrt (hsq_le.trans (mul_le_mul_of_nonneg_left (hM₄ k) (sq_nonneg M)))
          _ = M * Real.sqrt M₄ / Real.sqrt (((k : ℝ) + γ) ^ (2 * α)) := by
              rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM, Real.sqrt_div hM₄_nn]; ring
          _ = M * Real.sqrt M₄ * ((k : ℝ) + γ) ^ (-α) := by
              rw [show Real.sqrt (((k : ℝ) + γ) ^ (2 * α)) =
                  (((k : ℝ) + γ) ^ (2 * α)) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
                ← Real.rpow_mul ht_pos.le,
                show 2 * α * (1 / 2 : ℝ) = α by ring, div_eq_mul_inv,
                ← Real.rpow_neg ht_pos.le]
      have hsum_neg : ∑ k ∈ range n, ((k : ℝ) + γ) ^ (-α) ≤
          γ ^ (-α) + (1 / (1 - α)) * ((n : ℝ) + γ) ^ (1 - α) := by
        have hsplit : ∑ k ∈ range n, ((k : ℝ) + γ) ^ (-α) =
            γ ^ (-α) + ∑ k ∈ Finset.Ico 1 n, ((k : ℝ) + γ) ^ ((1 - α) - 1) := by
          have : range n = insert 0 (Finset.Ico 1 n) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [this, sum_insert (by simp)]
          simp only [Nat.cast_zero, zero_add]
          congr 1; refine sum_congr rfl fun k _ ↦ by congr 1; ring
        rw [hsplit]
        linarith [rpow_neg_sum_tel (q := 1 - α) hγ (by linarith) (by linarith) hn]
      calc Real.sqrt (∫ ω, ‖∑ k ∈ range n, (F (x k ω) - A (x k ω - xStar))‖ ^ 2 ∂μ)
          ≤ ∑ k ∈ range n, Real.sqrt (∫ ω, ‖F (x k ω) - A (x k ω - xStar)‖ ^ 2 ∂μ) := htri
        _ ≤ ∑ k ∈ range n, M * Real.sqrt M₄ * ((k : ℝ) + γ) ^ (-α) := sum_le_sum hterm
        _ = M * Real.sqrt M₄ * ∑ k ∈ range n, ((k : ℝ) + γ) ^ (-α) := (mul_sum _ _ _).symm
        _ ≤ M * Real.sqrt M₄ * (γ ^ (-α) + (1 / (1 - α)) * ((n : ℝ) + γ) ^ (1 - α)) :=
            mul_le_mul_of_nonneg_left hsum_neg (mul_nonneg hM (Real.sqrt_nonneg M₄))
    simpa using (hsqrt_H.pow 2).congr fun n ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hT_lp : ∀ n, MemLp (T n) 2 μ := fun n ↦
    (memLp_finsetSum (range n) fun k _ ↦
      ((hz_lp k).sub (hz_lp (k + 1))).const_smul (η k)⁻¹).const_smul _
  have hHn_lp : ∀ n, MemLp (H n) 2 μ := fun n ↦
    (memLp_finsetSum (range n) fun k _ ↦ hH_lp k).const_smul _
  have hR_tend : Tendsto (fun n ↦ ∫ ω, ‖R n ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have hsqrt_R : Tendsto (fun n ↦ Real.sqrt (∫ ω, ‖R n ω‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
      have hst : Tendsto (fun n ↦ Real.sqrt (∫ ω, ‖T n ω‖ ^ 2 ∂μ) +
          Real.sqrt (∫ ω, ‖H n ω‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
        simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hT_tend).add
          (Real.continuous_sqrt.tendsto 0 |>.comp hH_tend)
      refine squeeze_zero (fun _ ↦ Real.sqrt_nonneg _) (fun n ↦ ?_) hst
      change Real.sqrt (∫ ω, ‖(fun ω ↦ R n ω) ω‖ ^ 2 ∂μ) ≤ _
      have heq : (fun ω ↦ R n ω) = fun ω ↦ T n ω + H n ω := funext (hR_eq n)
      rw [heq]; exact l2_norm_add_le (hT_lp n) (hHn_lp n)
    simpa using (hsqrt_R.pow 2).congr fun n ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  exact ⟨fun n ↦ ⟨hS_lp n, hR_lp n⟩, hS_bd, hR_tend⟩

end NonlinearMomentHelpers

end OptimizationDynamics.StochasticOptimization
