/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MaximumPrinciple
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.OptimalControl.Stochastic.FBSDE

/-!
# Necessary Stochastic Maximum Principle for Convex Control Sets (`16.14`)

This module proves the necessary first-order Pontryagin stochastic maximum principle (`16.14`)
for `C^{1,1}` controlled Wiener SDE problems with convex admissible control set `U_set`:

* `necessary_stochastic_maximum_principle_convex`: if `sys_opt` minimizes the expected
  finite-horizon cost over all `StrongControlledSystem P` and `(p, q, β, p₀)` solves the
  adjoint BSDE along `sys_opt`, then almost everywhere on `(0, T] × Ω`,
  `(b_u(X*_t, u*_t) p_t + σ_u(X*_t, u*_t) q_t + ℓ_u(X*_t, u*_t)) (v - u*_t) ≥ 0`
  for all `v ∈ U_set`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace OptimizationDynamics.OptimalControl.Stochastic

/-! ### 1. Segment FTC and dominated `L²`/measure remainder convergence -/

private theorem segment_diff_of_hasFDerivAt (φ φ_x φ_u : ℝ → ℝ → ℝ)
    (hφ_diff : ∀ p : ℝ × ℝ, HasFDerivAt (Function.uncurry φ)
      (φ_x p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        φ_u p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hφx_cont : Continuous (Function.uncurry φ_x))
    (hφu_cont : Continuous (Function.uncurry φ_u)) (x dx u du : ℝ) :
    φ (x + dx) (u + du) - φ x u =
      (∫ s in (0 : ℝ)..1, φ_x (x + s * dx) (u + s * du)) * dx +
        (∫ s in (0 : ℝ)..1, φ_u (x + s * dx) (u + s * du)) * du := by
  let γ : ℝ → ℝ × ℝ := fun s ↦ (x + s * dx, u + s * du)
  have hγ : ∀ s, HasDerivAt γ (dx, du) s := fun s ↦ by
    have h1 := ((hasDerivAt_id s |>.mul_const dx).const_add x).prodMk
      ((hasDerivAt_id s |>.mul_const du).const_add u)
    simpa only [one_mul, id] using h1
  have h_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ φ (x + s * dx) (u + s * du))
        (φ_x (x + s * dx) (u + s * du) * dx + φ_u (x + s * dx) (u + s * du) * du) s := by
    intro s _
    have hcomp := (hφ_diff (γ s)).comp_hasDerivAt s (hγ s)
    simpa only [Function.comp_def, Function.uncurry_apply_pair, γ, add_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul] using hcomp
  have h_cont_x : Continuous (fun s : ℝ ↦ φ_x (x + s * dx) (u + s * du)) :=
    hφx_cont.comp ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const)))
  have h_cont_u : Continuous (fun s : ℝ ↦ φ_u (x + s * dx) (u + s * du)) :=
    hφu_cont.comp ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const)))
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
    (((h_cont_x.mul continuous_const).add (h_cont_u.mul continuous_const)).intervalIntegrable 0 1)
  have h_eq0 : φ (x + 0 * dx) (u + 0 * du) = φ x u := by simp
  have h_eq1 : φ (x + 1 * dx) (u + 1 * du) = φ (x + dx) (u + du) := by simp
  rw [h_eq1, h_eq0] at h_ftc
  have h_int_x : IntervalIntegrable (fun s ↦ φ_x (x + s * dx) (u + s * du) * dx) volume 0 1 :=
    (h_cont_x.mul continuous_const).intervalIntegrable 0 1
  have h_int_u : IntervalIntegrable (fun s ↦ φ_u (x + s * dx) (u + s * du) * du) volume 0 1 :=
    (h_cont_u.mul continuous_const).intervalIntegrable 0 1
  rw [← h_ftc, intervalIntegral.integral_add h_int_x h_int_u,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]

private theorem segment_diff_1d_of_hasDerivAt (g g_x : ℝ → ℝ)
    (hg_diff : ∀ x, HasDerivAt g (g_x x) x) (hgx_cont : Continuous g_x) (x dx : ℝ) :
    g (x + dx) - g x = (∫ s in (0 : ℝ)..1, g_x (x + s * dx)) * dx := by
  have h_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ g (x + s * dx)) (g_x (x + s * dx) * dx) s := fun s _ ↦ by
    have h1 := (hg_diff (x + s * dx)).comp s ((hasDerivAt_id s |>.mul_const dx).const_add x)
    simpa only [Function.comp_def, one_mul, id] using h1
  have h_cont : Continuous (fun s : ℝ ↦ g_x (x + s * dx)) :=
    hgx_cont.comp (continuous_const.add (continuous_id.mul continuous_const))
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
    ((h_cont.mul continuous_const).intervalIntegrable 0 1)
  have h_eq0 : g (x + 0 * dx) = g x := by simp
  have h_eq1 : g (x + 1 * dx) = g (x + dx) := by simp
  rw [h_eq1, h_eq0] at h_ftc
  rw [← h_ftc, intervalIntegral.integral_mul_const]

private theorem abs_intervalIntegral_le_of_le {ψ : ℝ → ℝ} {C : ℝ}
    (hψ : Continuous ψ) (hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |ψ s| ≤ C) :
    |∫ s in (0 : ℝ)..1, ψ s| ≤ C := by
  have h1 : |∫ s in (0 : ℝ)..1, ψ s| ≤ ∫ s in (0 : ℝ)..1, |ψ s| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
        (f := ψ) zero_le_one
  have h2 : ∫ s in (0 : ℝ)..1, |ψ s| ≤ ∫ _ in (0 : ℝ)..1, C :=
    intervalIntegral.integral_mono_on zero_le_one
      (hψ.abs.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1) hbd
  simpa using h1.trans h2

private theorem abs_sub_intervalIntegral_le_of_le {ψ : ℝ → ℝ} {c C : ℝ}
    (hψ : Continuous ψ) (hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |ψ s - c| ≤ C) :
    |(∫ s in (0 : ℝ)..1, ψ s) - c| ≤ C := by
  have hsub : (∫ s in (0 : ℝ)..1, ψ s) - c = ∫ s in (0 : ℝ)..1, (ψ s - c) := by
    have hc : IntervalIntegrable (fun _ : ℝ ↦ c) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    simpa using (intervalIntegral.integral_sub (hψ.intervalIntegrable 0 1) hc).symm
  rw [hsub]
  exact abs_intervalIntegral_le_of_le (hψ.sub continuous_const) hbd

private theorem tendsto_integral_mul_zero_of_tendsto_l2 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {W : α → ℝ} {R g : ℝ → α → ℝ} {M L : ℝ}
    (hW_int : Integrable W μ)
    (hR_meas : ∀ ε, AEStronglyMeasurable (R ε) μ) (hR_bd : ∀ ε x, |R ε x| ≤ M)
    (hR_lip : ∀ ε x, |R ε x| ≤ L * |g ε x|)
    (hg_int : ∀ ε, Integrable (fun x ↦ g ε x ^ 2) μ)
    (hg_tend : Tendsto (fun ε ↦ ∫ x, g ε x ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ ∫ x, W x * R ε x ∂μ) (𝓝[>] 0) (𝓝 0) := by
  refine Filter.tendsto_iff_seq_tendsto.mpr fun ε hε ↦ ?_
  have hg_seq : Tendsto (fun n ↦ ∫ x, g (ε n) x ^ 2 ∂μ) atTop (𝓝 0) := hg_tend.comp hε
  have h_in_meas : TendstoInMeasure μ (fun n ↦ g (ε n)) atTop 0 := by
    intro η hη
    by_cases htop : η = ⊤
    · subst htop
      have h_empty : ∀ n, {x | (⊤ : ENNReal) ≤ edist (g (ε n) x) ((0 : α → ℝ) x)} = ∅ :=
        fun n ↦ by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, edist_lt_top]
      have h0 : (fun n ↦ μ {x | (⊤ : ENNReal) ≤ edist (g (ε n) x) ((0 : α → ℝ) x)}) =
          fun _ ↦ 0 := funext fun n ↦ by rw [h_empty n, measure_empty]
      rw [h0]
      exact tendsto_const_nhds
    have hηpos : (0 : ℝ) < η.toReal := ENNReal.toReal_pos hη.ne' htop
    have h_lim : Tendsto (fun n ↦ ENNReal.ofReal ((∫ x, g (ε n) x ^ 2 ∂μ) / η.toReal ^ 2))
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n ↦ (∫ x, g (ε n) x ^ 2 ∂μ) / η.toReal ^ 2)
          atTop (𝓝 (0 / η.toReal ^ 2)) :=
        hg_seq.div_const (η.toReal ^ 2)
      rw [zero_div] at hdiv
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim
      (fun _ ↦ bot_le) fun n ↦ ?_
    have h_markov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg (g (ε n) x))
      (hg_int (ε n)) (η.toReal ^ 2)
    have h_set : {x | η ≤ edist (g (ε n) x) ((0 : α → ℝ) x)} =
        {x | η.toReal ^ 2 ≤ g (ε n) x ^ 2} := by
      ext x
      simp only [Set.mem_ofPred_eq, Pi.zero_apply]
      have h_eta : η = ENNReal.ofReal η.toReal := (ENNReal.ofReal_toReal htop).symm
      rw [edist_dist]
      conv_lhs => rw [h_eta]
      rw [ENNReal.ofReal_le_ofReal_iff dist_nonneg, Real.dist_eq, sub_zero]
      constructor
      · intro hx; nlinarith [abs_nonneg (g (ε n) x), sq_abs (g (ε n) x)]
      · intro hx
        have h_abs := Real.sqrt_le_sqrt hx
        rwa [Real.sqrt_sq hηpos.le, Real.sqrt_sq_eq_abs] at h_abs
    rw [h_set]
    have h_real_le : μ.real {x | η.toReal ^ 2 ≤ g (ε n) x ^ 2} ≤
        (∫ x, g (ε n) x ^ 2 ∂μ) / η.toReal ^ 2 :=
      (le_div_iff₀' (sq_pos_of_pos hηpos)).mpr h_markov
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x | η.toReal ^ 2 ≤ g (ε n) x ^ 2})]
    exact ENNReal.ofReal_le_ofReal h_real_le
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, _, hms⟩ := (h_in_meas.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have h_ae_lim : ∀ᵐ x ∂μ,
      Tendsto (fun k ↦ W x * R (ε (ns (ms k))) x) atTop (𝓝 0) := by
    filter_upwards [hms] with x hx
    have hR_to_0 : Tendsto (fun k ↦ |R (ε (ns (ms k))) x|) atTop (𝓝 0) := by
      have hx_norm : Tendsto (fun k ↦ |g (ε (ns (ms k))) x|) atTop (𝓝 0) := by
        simpa [Real.norm_eq_abs] using hx.norm
      have hx_abs : Tendsto (fun k ↦ L * |g (ε (ns (ms k))) x|) atTop (𝓝 (L * 0)) :=
        tendsto_const_nhds.mul hx_norm
      rw [mul_zero] at hx_abs
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx_abs
        (fun _ ↦ abs_nonneg _) fun k ↦ hR_lip (ε (ns (ms k))) x
    have h_prod_0 : Tendsto (fun k ↦ |W x * R (ε (ns (ms k))) x|) atTop (𝓝 (|W x| * 0)) := by
      simpa [abs_mul] using tendsto_const_nhds.mul hR_to_0
    rw [mul_zero] at h_prod_0
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h_prod_0)
  have h_dom := tendsto_integral_of_dominated_convergence (fun x ↦ M * |W x|)
    (fun k ↦ (hW_int.aestronglyMeasurable.mul (hR_meas (ε (ns (ms k)))) :
      AEStronglyMeasurable (fun x ↦ W x * R (ε (ns (ms k))) x) μ))
    (hW_int.abs.const_mul M) (fun k ↦ ae_of_all _ fun x ↦ ?_) h_ae_lim
  · simpa only [Function.comp_def, Pi.mul_apply, integral_zero] using h_dom
  · rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hR_bd (ε (ns (ms k))) x) (abs_nonneg (W x))

private theorem tendsto_integral_mul_mul_zero_of_l2 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {Q : α → ℝ} {R D g : ℝ → α → ℝ} {M L C : ℝ}
    (hQ_mem : MemLp Q 2 μ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hR_meas : ∀ ε, AEStronglyMeasurable (R ε) μ) (hR_bd : ∀ ε x, |R ε x| ≤ M)
    (hR_lip : ∀ ε x, |R ε x| ≤ L * |g ε x|)
    (hg_int : ∀ ε, Integrable (fun x ↦ g ε x ^ 2) μ)
    (hg_tend : Tendsto (fun ε ↦ ∫ x, g ε x ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0))
    (hD_mem : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, MemLp (D ε) 2 μ)
    (hD_bd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∫ x, D ε x ^ 2 ∂μ ≤ C) :
    Tendsto (fun ε ↦ ∫ x, Q x * R ε x * D ε x ∂μ) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  let t : ℝ := η / (C + 1)
  have ht : 0 < t := div_pos hη (by linarith)
  have hQR_tend : Tendsto (fun ε ↦ ∫ x, Q x ^ 2 * |R ε x| ∂μ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_integral_mul_zero_of_tendsto_l2 hQ_mem.integrable_sq
      (fun ε ↦ continuous_abs.comp_aestronglyMeasurable (hR_meas ε))
      (fun ε x ↦ by simpa only [abs_abs] using hR_bd ε x)
      (fun ε x ↦ by simpa only [abs_abs] using hR_lip ε x)
      hg_int hg_tend
  have hQR_lim := (Metric.tendsto_nhds.mp hQR_tend) (η * t / (M + 1)) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hQR_lim] with ε hε hqr
  simp only [Real.dist_eq, sub_zero] at hqr ⊢
  have hQR_mem : MemLp (fun x ↦ Q x * R ε x) 2 μ := by
    refine (hQ_mem.abs.const_mul M).mono'
      (hQ_mem.aestronglyMeasurable.mul (hR_meas ε)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hR_bd ε x) (abs_nonneg (Q x))
  have hD_m := hD_mem ε hε
  have h_prod_int : Integrable (fun x ↦ Q x * R ε x * D ε x) μ := hQR_mem.integrable_mul hD_m
  have h_sq_le : ∫ x, (Q x * R ε x) ^ 2 ∂μ ≤ M * ∫ x, Q x ^ 2 * |R ε x| ∂μ := by
    rw [← integral_const_mul]
    have h_int_qr : Integrable (fun x ↦ Q x ^ 2 * |R ε x|) μ :=
      (hQ_mem.integrable_sq.const_mul M).mono'
        ((hQ_mem.aestronglyMeasurable.pow 2).mul
          (continuous_abs.comp_aestronglyMeasurable (hR_meas ε)))
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)), mul_comm]
          exact mul_le_mul_of_nonneg_right (hR_bd ε x) (sq_nonneg (Q x)))
    refine integral_mono hQR_mem.integrable_sq (h_int_qr.const_mul M) fun x ↦ ?_
    calc (Q x * R ε x) ^ 2 = Q x ^ 2 * (|R ε x| * |R ε x|) := by
          rw [mul_pow, ← sq_abs (R ε x), sq (|R ε x|)]
      _ ≤ Q x ^ 2 * (M * |R ε x|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hR_bd ε x) (abs_nonneg _)) (sq_nonneg _)
      _ = M * (Q x ^ 2 * |R ε x|) := by ring
  have h_maj_int : Integrable (fun x ↦ (1 / (2 * t)) * (Q x * R ε x) ^ 2 + (t / 2) * D ε x ^ 2)
      μ := (hQR_mem.integrable_sq.const_mul _).add (hD_m.integrable_sq.const_mul _)
  have h_abs_int : |∫ x, Q x * R ε x * D ε x ∂μ| ≤
      ∫ x, ((1 / (2 * t)) * (Q x * R ε x) ^ 2 + (t / 2) * D ε x ^ 2) ∂μ := by
    calc |∫ x, Q x * R ε x * D ε x ∂μ|
        ≤ ∫ x, |Q x * R ε x * D ε x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, ((1 / (2 * t)) * (Q x * R ε x) ^ 2 + (t / 2) * D ε x ^ 2) ∂μ := by
          refine integral_mono h_prod_int.abs h_maj_int fun x ↦ ?_
          have hsq : 0 ≤ (|Q x * R ε x| - t * |D ε x|) ^ 2 := sq_nonneg _
          have h_2t : 2 * t * |Q x * R ε x * D ε x| ≤ (Q x * R ε x) ^ 2 + t ^ 2 * D ε x ^ 2 := by
            rw [abs_mul]; nlinarith [sq_abs (Q x * R ε x), sq_abs (D ε x)]
          have h_inv : 0 < 2 * t := by positivity
          calc |Q x * R ε x * D ε x|
              = (2 * t * |Q x * R ε x * D ε x|) / (2 * t) := by field_simp [h_inv.ne']
            _ ≤ ((Q x * R ε x) ^ 2 + t ^ 2 * D ε x ^ 2) / (2 * t) :=
                div_le_div_of_nonneg_right h_2t h_inv.le
            _ = (1 / (2 * t)) * (Q x * R ε x) ^ 2 + (t / 2) * D ε x ^ 2 := by
                field_simp [ht.ne']
  rw [integral_add (hQR_mem.integrable_sq.const_mul _) (hD_m.integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul] at h_abs_int
  have h1 : (1 / (2 * t)) * ∫ x, (Q x * R ε x) ^ 2 ∂μ ≤
      (1 / (2 * t)) * (M * ∫ x, Q x ^ 2 * |R ε x| ∂μ) :=
    mul_le_mul_of_nonneg_left h_sq_le (by positivity)
  have h_qr_nn : 0 ≤ ∫ x, Q x ^ 2 * |R ε x| ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _)
  rw [abs_of_nonneg h_qr_nn] at hqr
  have h2 : (1 / (2 * t)) * (M * ∫ x, Q x ^ 2 * |R ε x| ∂μ) < η / 2 := by
    have hmul : M * ∫ x, Q x ^ 2 * |R ε x| ∂μ < (M + 1) * (η * t / (M + 1)) := by
      rcases eq_or_lt_of_le hM with rfl | hMp
      · simp only [zero_mul, zero_add, one_mul]; positivity
      · nlinarith
    have h_eq : (M + 1) * (η * t / (M + 1)) = η * t := by
      have hm1 : M + 1 ≠ 0 := by linarith
      field_simp [hm1]
    rw [h_eq] at hmul
    have hdiv := mul_lt_mul_of_pos_left hmul (by positivity : 0 < 1 / (2 * t))
    have h_eq2 : (1 / (2 * t)) * (η * t) = η / 2 := by field_simp [ht.ne']
    linarith [hdiv, h_eq2]
  have h3 : (t / 2) * ∫ x, D ε x ^ 2 ∂μ ≤ η / 2 := by
    have hmul : (t / 2) * ∫ x, D ε x ^ 2 ∂μ ≤ (t / 2) * C :=
      mul_le_mul_of_nonneg_left (hD_bd ε hε) (by positivity)
    have hC1 : (t / 2) * C ≤ (t / 2) * (C + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h_eq3 : (t / 2) * (C + 1) = η / 2 := by
      dsimp only [t]
      have hc1 : C + 1 ≠ 0 := by linarith
      field_simp [hc1]
    linarith
  linarith [h_abs_int, h1, h2, h3]

private theorem stronglyMeasurable_intervalIntegral {α : Type*} [MeasurableSpace α]
    (F0 : ℝ → α → ℝ) (hF : StronglyMeasurable (Function.uncurry F0)) :
    StronglyMeasurable (fun a ↦ ∫ s in (0 : ℝ)..1, F0 s a) := by
  let μ1 : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)
  have h1 := hF.integral_prod_left (μ := μ1)
  simpa [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), μ1] using h1

private theorem stronglyMeasurable_seg_avg_pred
    {Xε X0 u0 δu : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hXε : StronglyMeasurable[wienerFiltration.predictable] (Function.uncurry Xε))
    (hX0 : StronglyMeasurable[wienerFiltration.predictable] (Function.uncurry X0))
    (hu0 : StronglyMeasurable[wienerFiltration.predictable] (Function.uncurry u0))
    (hδu : StronglyMeasurable[wienerFiltration.predictable] (Function.uncurry δu))
    {φ_d : ℝ → ℝ → ℝ} (hφc : Continuous (Function.uncurry φ_d)) (ε : ℝ) :
    StronglyMeasurable[wienerFiltration.predictable] (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
      (∫ s in (0 : ℝ)..1,
        φ_d (X0 z.1 z.2 + s * (Xε z.1 z.2 - X0 z.1 z.2))
          (u0 z.1 z.2 + s * (ε * δu z.1 z.2))) -
        φ_d (X0 z.1 z.2) (u0 z.1 z.2)) := by
  let : MeasurableSpace (ℝ≥0 × C(ℝ≥0, ℝ)) := wienerFiltration.predictable
  let F0 : ℝ → ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun s z ↦
    φ_d (X0 z.1 z.2 + s * (Xε z.1 z.2 - X0 z.1 z.2)) (u0 z.1 z.2 + s * (ε * δu z.1 z.2))
  have hF_sm : StronglyMeasurable (Function.uncurry F0) :=
    (hφc.measurable.comp (((hX0.measurable.comp measurable_snd).add
        (measurable_fst.mul ((hXε.measurable.sub hX0.measurable).comp
          measurable_snd))).prodMk
      ((hu0.measurable.comp measurable_snd).add (measurable_fst.mul
        ((hδu.measurable.comp measurable_snd).const_mul ε))))).stronglyMeasurable
  exact (stronglyMeasurable_intervalIntegral F0 hF_sm).sub
    (hφc.measurable.comp (hX0.measurable.prodMk hu0.measurable)).stronglyMeasurable

private theorem stronglyMeasurable_seg_avg_T {T : ℝ≥0}
    {Xε_T X0_T : C(ℝ≥0, ℝ) → ℝ}
    (hXε : StronglyMeasurable[wienerFiltration T] Xε_T)
    (hX0 : StronglyMeasurable[wienerFiltration T] X0_T)
    {g_x : ℝ → ℝ} (hgxc : Continuous g_x) :
    StronglyMeasurable[wienerFiltration T] (fun ω : C(ℝ≥0, ℝ) ↦
      (∫ s in (0 : ℝ)..1, g_x (X0_T ω + s * (Xε_T ω - X0_T ω))) - g_x (X0_T ω)) := by
  let : MeasurableSpace C(ℝ≥0, ℝ) := wienerFiltration T
  let F0 : ℝ → C(ℝ≥0, ℝ) → ℝ := fun s ω ↦ g_x (X0_T ω + s * (Xε_T ω - X0_T ω))
  have hF_sm : StronglyMeasurable (Function.uncurry F0) :=
    (hgxc.measurable.comp ((hX0.measurable.comp measurable_snd).add
      (measurable_fst.mul ((hXε.measurable.sub hX0.measurable).comp
        measurable_snd)))).stronglyMeasurable
  exact (stronglyMeasurable_intervalIntegral F0 hF_sm).sub
    (hgxc.measurable.comp hX0.measurable).stronglyMeasurable

private theorem lip_from_bounded_fderiv (φ φ_x φ_u : ℝ → ℝ → ℝ) {M : ℝ≥0}
    (hdiff : ∀ r : ℝ × ℝ, HasFDerivAt (Function.uncurry φ)
      (φ_x r.1 r.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        φ_u r.1 r.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) r)
    (hxc : Continuous (Function.uncurry φ_x)) (huc : Continuous (Function.uncurry φ_u))
    (hxb : ∀ x u, |φ_x x u| ≤ (M : ℝ)) (hub : ∀ x u, |φ_u x u| ≤ (M : ℝ))
    (x₁ u₁ x₂ u₂ : ℝ) :
    |φ x₁ u₁ - φ x₂ u₂| ≤ (M : ℝ) * |x₁ - x₂| + (M : ℝ) * |u₁ - u₂| := by
  have hs := segment_diff_of_hasFDerivAt φ φ_x φ_u hdiff hxc huc x₂ (x₁ - x₂) u₂ (u₁ - u₂)
  simp only [add_sub_cancel] at hs; rw [hs]
  have hix : |∫ s in (0 : ℝ)..1, φ_x (x₂ + s * (x₁ - x₂)) (u₂ + s * (u₁ - u₂))| ≤ (M : ℝ) := by
    have h1 : |∫ s in (0 : ℝ)..1, φ_x (x₂ + s * (x₁ - x₂)) (u₂ + s * (u₁ - u₂))| ≤
        ∫ s in (0 : ℝ)..1, |φ_x (x₂ + s * (x₁ - x₂)) (u₂ + s * (u₁ - u₂))| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
          (f := fun s ↦ φ_x (x₂ + s * (x₁ - x₂)) (u₂ + s * (u₁ - u₂))) zero_le_one
    have h2 : ∫ s in (0 : ℝ)..1, |φ_x (x₂ + s * (x₁ - x₂)) (u₂ + s * (u₁ - u₂))| ≤
        ∫ _ in (0 : ℝ)..1, (M : ℝ) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((hxc.comp ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
          (continuous_const.add (continuous_id.mul continuous_const)))).abs.intervalIntegrable
          0 1) (continuous_const.intervalIntegrable 0 1) fun s _ ↦ hxb _ _
    simpa using h1.trans h2
  have hiu : |∫ s in (0 : ℝ)..1, φ_u (x₂ + s * (x₁ - x₂)) (u₂ + s * (u₁ - u₂))| ≤ (M : ℝ) := by
    have h1 : |∫ s in (0 : ℝ)..1, φ_u (x₂ + s * (x₁ - x₂)) (u₂ + s * (u₁ - u₂))| ≤
        ∫ s in (0 : ℝ)..1, |φ_u (x₂ + s * (x₁ - x₂)) (u₂ + s * (u₁ - u₂))| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
          (f := fun s ↦ φ_u (x₂ + s * (x₁ - x₂)) (u₂ + s * (u₁ - u₂))) zero_le_one
    have h2 : ∫ s in (0 : ℝ)..1, |φ_u (x₂ + s * (x₁ - x₂)) (u₂ + s * (u₁ - u₂))| ≤
        ∫ _ in (0 : ℝ)..1, (M : ℝ) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((huc.comp ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
          (continuous_const.add (continuous_id.mul continuous_const)))).abs.intervalIntegrable
          0 1) (continuous_const.intervalIntegrable 0 1) fun s _ ↦ hub _ _
    simpa using h1.trans h2
  calc |(∫ s in (0 : ℝ)..1, φ_x (x₂ + s * (x₁ - x₂)) (u₂ + s * (u₁ - u₂))) * (x₁ - x₂) +
        (∫ s in (0 : ℝ)..1, φ_u (x₂ + s * (x₁ - x₂)) (u₂ + s * (u₁ - u₂))) * (u₁ - u₂)|
      ≤ |∫ s in (0 : ℝ)..1, φ_x (x₂ + s * (x₁ - x₂)) (u₂ + s * (u₁ - u₂))| * |x₁ - x₂| +
          |∫ s in (0 : ℝ)..1, φ_u (x₂ + s * (x₁ - x₂)) (u₂ + s * (u₁ - u₂))| * |u₁ - u₂| :=
        (abs_add_le _ _).trans_eq (by simp only [abs_mul])
    _ ≤ (M : ℝ) * |x₁ - x₂| + (M : ℝ) * |u₁ - u₂| :=
        add_le_add (mul_le_mul_of_nonneg_right hix (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hiu (abs_nonneg _))

private theorem controlled_sde_convex_perturbation
    {T : ℝ≥0} {U_set : Set ℝ} {P : StochasticControlProblem T U_set}
    (hU_conv : Convex ℝ U_set)
    (hb_cont : Continuous (Function.uncurry P.drift))
    (hσ_cont : Continuous (Function.uncurry P.diffusion))
    {M : ℝ≥0}
    (hb_lip_2 : ∀ x₁ u₁ x₂ u₂, |P.drift x₁ u₁ - P.drift x₂ u₂| ≤
      (M : ℝ) * |x₁ - x₂| + (M : ℝ) * |u₁ - u₂|)
    (hσ_lip_2 : ∀ x₁ u₁ x₂ u₂, |P.diffusion x₁ u₁ - P.diffusion x₂ u₂| ≤
      (M : ℝ) * |x₁ - x₂| + (M : ℝ) * |u₁ - u₂|)
    (hb_gr : ∀ x u, |P.drift x u| ≤ (|P.drift 0 0| + (M : ℝ)) * (1 + |x| + |u|))
    (hσ_gr : ∀ x u, |P.diffusion x u| ≤ (|P.diffusion 0 0| + (M : ℝ)) * (1 + |x| + |u|))
    (sys_opt : StrongControlledSystem P)
    (hX_opt_sm : StronglyMeasurable[wienerFiltration.predictable]
      (Function.uncurry sys_opt.state))
    (hu_opt_sm : StronglyMeasurable[wienerFiltration.predictable]
      (Function.uncurry sys_opt.control.process))
    (hT : 0 < (T : ℝ)) (u : WienerAdmissibleControl T U_set)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ sysε : StrongControlledSystem P,
      (∀ t ω, sysε.control.process t ω =
        sys_opt.control.process t ω + ε * (u.process t ω - sys_opt.control.process t ω)) ∧
      (∀ t ≤ T, ∫ ω, (sysε.state t ω - sys_opt.state t ω) ^ 2 ∂wienerMeasure ≤
        (2 * (T : ℝ) * (M : ℝ) ^ 2 + 2 * (M : ℝ) ^ 2) *
          Real.exp (1 + 2 * (T : ℝ) ^ 2 * (M : ℝ) ^ 2 + 2 * (T : ℝ) * (M : ℝ) ^ 2) *
          (∫ z, (u.process z.1 z.2 - sys_opt.control.process z.1 z.2) ^ 2
            ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
              (μ := wienerMeasure) T wienerFiltration)) * ε ^ 2) := by
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  let δu : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦ u.process t ω - sys_opt.control.process t ω
  have hδu_mem : MemLp (Function.uncurry δu) 2 μ_trim := u.memLp.sub sys_opt.control.memLp
  let up : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦
    (1 - ε) * sys_opt.control.process t ω + ε * u.process t ω
  have hup_pred : IsStronglyPredictable wienerFiltration up :=
    (sys_opt.control.predictable.const_mul (1 - ε)).add (u.predictable.const_mul ε)
  have hup_mem : MemLp (Function.uncurry up) 2 μ_trim :=
    (sys_opt.control.memLp.const_mul (1 - ε)).add (u.memLp.const_mul ε)
  have hup_U : ∀ t ω, up t ω ∈ U_set := fun t ω ↦
    hU_conv (sys_opt.control.mem_constraint t ω) (u.mem_constraint t ω)
      (sub_nonneg.mpr hε.2.le) hε.1.le (by ring)
  let c : WienerAdmissibleControl T U_set := ⟨up, hup_pred, hup_mem, hup_U⟩
  let bu : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ := fun t ω x ↦ P.drift x (c.process t ω)
  let σu : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ := fun t ω x ↦ P.diffusion x (c.process t ω)
  have hbu_meas : ∀ x, StronglyMeasurable[wienerFiltration.predictable]
      (fun z ↦ bu z.1 z.2 x) := fun x ↦
    (hb_cont.measurable.comp (measurable_const.prodMk hup_pred.measurable)).stronglyMeasurable
  have hσu_meas : ∀ x, StronglyMeasurable[wienerFiltration.predictable]
      (fun z ↦ σu z.1 z.2 x) := fun x ↦
    (hσ_cont.measurable.comp (measurable_const.prodMk hup_pred.measurable)).stronglyMeasurable
  have hbu_lip : ∀ t ω, LipschitzWith M (bu t ω) := fun t ω ↦
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      simpa [Real.dist_eq, sub_self] using hb_lip_2 x₁ (up t ω) x₂ (up t ω)
  have hσu_lip : ∀ t ω, LipschitzWith M (σu t ω) := fun t ω ↦
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      simpa [Real.dist_eq, sub_self] using hσ_lip_2 x₁ (up t ω) x₂ (up t ω)
  have hbu0 : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ bu z.1 z.2 0) 2 μ_trim := by
    refine (((memLp_const (1 : ℝ)).add hup_mem.abs).const_mul
      (|P.drift 0 0| + (M : ℝ))).mono' (hbu_meas 0).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]
        have h1 := hb_gr 0 (up z.1 z.2); simp only [abs_zero, add_zero] at h1; exact h1)
  have hσu0 : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ σu z.1 z.2 0) 2 μ_trim := by
    refine (((memLp_const (1 : ℝ)).add hup_mem.abs).const_mul
      (|P.diffusion 0 0| + (M : ℝ))).mono' (hσu_meas 0).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]
        have h1 := hσ_gr 0 (up z.1 z.2); simp only [abs_zero, add_zero] at h1; exact h1)
  obtain ⟨Xε, Hε, hsolε, _, _⟩ := exists_unique_random_lipschitz_sde
    isBrownianReal_wienerMeasure.toIsPreBrownianReal T ContinuousMap.measurable_eval
    (fun ω ↦ ω.continuous) bu σu hbu_meas hσu_meas hbu_lip hσu_lip hbu0 hσu0 P.x₀
  have hc_eq : ∀ t ω, c.process t ω = sys_opt.control.process t ω + ε * δu t ω := fun t ω ↦ by
    dsimp [c, up, δu]; ring
  let sysε : StrongControlledSystem P := ⟨c, Xε, Hε, hsolε⟩
  refine ⟨sysε, hc_eq, fun t htT ↦ ?_⟩
  let b₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ := fun s ω x ↦ P.drift x (sys_opt.control.process s ω)
  let σ₂ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ := fun s ω x ↦ P.diffusion x (sys_opt.control.process s ω)
  have hb₂_meas : ∀ x, StronglyMeasurable[wienerFiltration.predictable]
      (fun z ↦ b₂ z.1 z.2 x) := fun x ↦
    (hb_cont.measurable.comp
      (measurable_const.prodMk sys_opt.control.predictable.measurable)).stronglyMeasurable
  have hb₂_lip : ∀ s ω, LipschitzWith M (b₂ s ω) := fun s ω ↦
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      simpa [Real.dist_eq, sub_self] using
        hb_lip_2 x₁ (sys_opt.control.process s ω) x₂ (sys_opt.control.process s ω)
  have hb₂0 : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b₂ z.1 z.2 0) 2 μ_trim := by
    refine (((memLp_const (1 : ℝ)).add sys_opt.control.memLp.abs).const_mul
      (|P.drift 0 0| + (M : ℝ))).mono' (hb₂_meas 0).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]
        have h1 := hb_gr 0 (sys_opt.control.process z.1 z.2)
        simp only [abs_zero, add_zero] at h1; exact h1)
  have mk_diff_bounds : ∀ {φ : ℝ → ℝ → ℝ}, Continuous (Function.uncurry φ) →
      (∀ x₁ u₁ x₂ u₂, |φ x₁ u₁ - φ x₂ u₂| ≤ (M : ℝ) * |x₁ - x₂| + (M : ℝ) * |u₁ - u₂|) →
      MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
          φ (sys_opt.state z.1 z.2) (c.process z.1 z.2) -
            φ (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) 2 μ_trim ∧
        ∫ z, (φ (sys_opt.state z.1 z.2) (c.process z.1 z.2) -
            φ (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) ^ 2 ∂μ_trim ≤
          (M : ℝ) ^ 2 * ε ^ 2 * ∫ z, δu z.1 z.2 ^ 2 ∂μ_trim := by
    intro φ hφc hφ_lip
    have hsm : StronglyMeasurable[wienerFiltration.predictable] (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        φ (sys_opt.state z.1 z.2) (c.process z.1 z.2) -
          φ (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) :=
      ((hφc.measurable.comp (hX_opt_sm.measurable.prodMk c.predictable.measurable)).sub
        (hφc.measurable.comp
          (hX_opt_sm.measurable.prodMk hu_opt_sm.measurable))).stronglyMeasurable
    have hpt : ∀ z : ℝ≥0 × C(ℝ≥0, ℝ),
        |φ (sys_opt.state z.1 z.2) (c.process z.1 z.2) -
          φ (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)| ≤
          (M : ℝ) * (ε * |δu z.1 z.2|) := fun z ↦ by
      have hl := hφ_lip (sys_opt.state z.1 z.2) (c.process z.1 z.2)
        (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)
      simp only [sub_self, abs_zero, mul_zero, zero_add] at hl
      rw [hc_eq z.1 z.2, add_sub_cancel_left, abs_mul, abs_of_pos hε.1] at hl
      rw [hc_eq z.1 z.2]
      exact hl
    have hmem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        φ (sys_opt.state z.1 z.2) (c.process z.1 z.2) -
          φ (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) 2 μ_trim :=
      (hδu_mem.abs.const_mul (ε * (M : ℝ))).mono' hsm.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]
          exact (hpt z).trans_eq (by
            simp only [Pi.abs_apply, Function.uncurry]
            ring))
    refine ⟨hmem, ?_⟩
    rw [← integral_const_mul]
    refine integral_mono hmem.integrable_sq
        (hδu_mem.integrable_sq.const_mul ((M : ℝ) ^ 2 * ε ^ 2)) fun z ↦ ?_
    have hp := pow_le_pow_left₀ (abs_nonneg _) (hpt z) 2
    rw [sq_abs, mul_pow, mul_pow, sq_abs] at hp
    exact hp.trans_eq (by ring)
  obtain ⟨hdb_mem, hdb_int⟩ := mk_diff_bounds hb_cont hb_lip_2
  obtain ⟨hdσ_mem, hdσ_int⟩ := mk_diff_bounds hσ_cont hσ_lip_2
  have h_l2 := forward_sde_sub_l2_le hT bu σu b₂ σ₂ P.x₀ Xε sys_opt.state Hε
    sys_opt.diffusionIntegrand hsolε sys_opt.isSolution hbu_meas hbu_lip hσu_lip hbu0
    hb₂_meas hb₂_lip hb₂0 hdb_mem hdσ_mem t htT
  have h_mul_exp : (2 * (T : ℝ) * ∫ z, (bu z.1 z.2 (sys_opt.state z.1 z.2) -
          b₂ z.1 z.2 (sys_opt.state z.1 z.2)) ^ 2 ∂μ_trim +
        2 * ∫ z, (σu z.1 z.2 (sys_opt.state z.1 z.2) -
          σ₂ z.1 z.2 (sys_opt.state z.1 z.2)) ^ 2 ∂μ_trim) *
      Real.exp (1 + 2 * (T : ℝ) ^ 2 * (M : ℝ) ^ 2 + 2 * (T : ℝ) * (M : ℝ) ^ 2) ≤
      (2 * (T : ℝ) * (M : ℝ) ^ 2 + 2 * (M : ℝ) ^ 2) *
        Real.exp (1 + 2 * (T : ℝ) ^ 2 * (M : ℝ) ^ 2 + 2 * (T : ℝ) * (M : ℝ) ^ 2) *
        (∫ z, δu z.1 z.2 ^ 2 ∂μ_trim) * ε ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdb_int (by positivity : 0 ≤ 2 * (T : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hdσ_int (by positivity : 0 ≤ (2 : ℝ))
    have h3 := mul_le_mul_of_nonneg_right (add_le_add h1 h2)
      (Real.exp_pos (1 + 2 * (T : ℝ) ^ 2 * (M : ℝ) ^ 2 + 2 * (T : ℝ) * (M : ℝ) ^ 2)).le
    have h_rw : (2 * (T : ℝ) * ((M : ℝ) ^ 2 * ε ^ 2 * ∫ z, δu z.1 z.2 ^ 2 ∂μ_trim) +
          2 * ((M : ℝ) ^ 2 * ε ^ 2 * ∫ z, δu z.1 z.2 ^ 2 ∂μ_trim)) *
          Real.exp (1 + 2 * (T : ℝ) ^ 2 * (M : ℝ) ^ 2 + 2 * (T : ℝ) * (M : ℝ) ^ 2) =
        (2 * (T : ℝ) * (M : ℝ) ^ 2 + 2 * (M : ℝ) ^ 2) *
          Real.exp (1 + 2 * (T : ℝ) ^ 2 * (M : ℝ) ^ 2 + 2 * (T : ℝ) * (M : ℝ) ^ 2) *
          (∫ z, δu z.1 z.2 ^ 2 ∂μ_trim) * ε ^ 2 := by ring
    linarith [h3, h_rw]
  exact h_l2.trans h_mul_exp

private structure SmoothSMP {T : ℝ≥0} {U_set : Set ℝ} (P : StochasticControlProblem T U_set)
    (b_x b_u σ_x σ_u ℓ_x ℓ_u : ℝ → ℝ → ℝ) (g_x : ℝ → ℝ) (M L : ℝ≥0) : Prop where
  hb_diff : ∀ q : ℝ × ℝ, HasFDerivAt (Function.uncurry P.drift)
    (b_x q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + b_u q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q
  hσ_diff : ∀ q : ℝ × ℝ, HasFDerivAt (Function.uncurry P.diffusion)
    (σ_x q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + σ_u q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q
  hℓ_diff : ∀ q : ℝ × ℝ, HasFDerivAt (Function.uncurry P.runningCost)
    (ℓ_x q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + ℓ_u q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q
  hg_diff : ∀ x, HasDerivAt P.terminalCost (g_x x) x
  hbx_cont : Continuous (Function.uncurry b_x)
  hbu_cont : Continuous (Function.uncurry b_u)
  hσx_cont : Continuous (Function.uncurry σ_x)
  hσu_cont : Continuous (Function.uncurry σ_u)
  hℓx_cont : Continuous (Function.uncurry ℓ_x)
  hℓu_cont : Continuous (Function.uncurry ℓ_u)
  hgx_cont : Continuous g_x
  hbx_bd : ∀ x u, |b_x x u| ≤ (M : ℝ)
  hbu_bd : ∀ x u, |b_u x u| ≤ (M : ℝ)
  hσx_bd : ∀ x u, |σ_x x u| ≤ (M : ℝ)
  hσu_bd : ∀ x u, |σ_u x u| ≤ (M : ℝ)
  hℓx_bd : ∀ x u, |ℓ_x x u| ≤ (M : ℝ)
  hℓu_bd : ∀ x u, |ℓ_u x u| ≤ (M : ℝ)
  hgx_bd : ∀ x, |g_x x| ≤ (M : ℝ)
  hbx_lip : ∀ x₁ u₁ x₂ u₂, |b_x x₁ u₁ - b_x x₂ u₂| ≤ (L : ℝ) * (|x₁ - x₂| + |u₁ - u₂|)
  hbu_lip : ∀ x₁ u₁ x₂ u₂, |b_u x₁ u₁ - b_u x₂ u₂| ≤ (L : ℝ) * (|x₁ - x₂| + |u₁ - u₂|)
  hσx_lip : ∀ x₁ u₁ x₂ u₂, |σ_x x₁ u₁ - σ_x x₂ u₂| ≤ (L : ℝ) * (|x₁ - x₂| + |u₁ - u₂|)
  hσu_lip : ∀ x₁ u₁ x₂ u₂, |σ_u x₁ u₁ - σ_u x₂ u₂| ≤ (L : ℝ) * (|x₁ - x₂| + |u₁ - u₂|)
  hℓx_lip : ∀ x₁ u₁ x₂ u₂, |ℓ_x x₁ u₁ - ℓ_x x₂ u₂| ≤ (L : ℝ) * (|x₁ - x₂| + |u₁ - u₂|)
  hℓu_lip : ∀ x₁ u₁ x₂ u₂, |ℓ_u x₁ u₁ - ℓ_u x₂ u₂| ≤ (L : ℝ) * (|x₁ - x₂| + |u₁ - u₂|)
  hgx_lip : ∀ x₁ x₂, |g_x x₁ - g_x x₂| ≤ (L : ℝ) * |x₁ - x₂|

private theorem necessary_smp_variational_integral
    {T : ℝ≥0} {U_set : Set ℝ} {P : StochasticControlProblem T U_set}
    (hU_conv : Convex ℝ U_set)
    {b_x b_u σ_x σ_u ℓ_x ℓ_u : ℝ → ℝ → ℝ} {g_x : ℝ → ℝ} {M L : ℝ≥0}
    (hS : SmoothSMP P b_x b_u σ_x σ_u ℓ_x ℓ_u g_x M L)
    (sys_opt : StrongControlledSystem P)
    (hopt : ∀ sys : StrongControlledSystem P,
      expectedHorizonCost wienerMeasure T P.runningCost P.terminalCost
          sys_opt.state sys_opt.control.process ≤
        expectedHorizonCost wienerMeasure T P.runningCost P.terminalCost
          sys.state sys.control.process)
    {p : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {q β : PredictableL2 wienerMeasure wienerFiltration T}
    {p₀ : C(ℝ≥0, ℝ) → ℝ}
    (hadj : IsStochasticAdjointSolution P b_x σ_x ℓ_x g_x sys_opt p q β p₀)
    (hp_pred : IsStronglyPredictable wienerFiltration p) (hT0 : T ≠ 0)
    (hX_opt_sm : StronglyMeasurable[wienerFiltration.predictable] (Function.uncurry sys_opt.state))
    (hu_opt_sm : StronglyMeasurable[wienerFiltration.predictable]
      (Function.uncurry sys_opt.control.process))
    (hp_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ p z.1 z.2) 2
      (MathFin.FilteredIto.CommonPredictable.trimMeasureT (μ := wienerMeasure) T wienerFiltration))
    (u : WienerAdmissibleControl T U_set) :
    0 ≤ ∫ z : ℝ≥0 × C(ℝ≥0, ℝ),
      (b_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * p z.1 z.2 +
        σ_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * q z +
        ℓ_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) *
        (u.process z.1 z.2 - sys_opt.control.process z.1 z.2)
      ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration) := by
  rcases hS with ⟨hb_diff, hσ_diff, hℓ_diff, hg_diff, hbx_cont, hbu_cont, hσx_cont, hσu_cont,
    hℓx_cont, hℓu_cont, hgx_cont, hbx_bd, hbu_bd, hσx_bd, hσu_bd, hℓx_bd, hℓu_bd, hgx_bd,
    hbx_lip, hbu_lip, hσx_lip, hσu_lip, hℓx_lip, hℓu_lip, hgx_lip⟩
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  let μT := MathFin.FilteredIto.CommonPredictable.timeMeasureT T
  have hT : 0 < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
  have hb_cont : Continuous (Function.uncurry P.drift) :=
    continuous_iff_continuousAt.mpr fun r ↦ (hb_diff r).continuousAt
  have hσ_cont : Continuous (Function.uncurry P.diffusion) :=
    continuous_iff_continuousAt.mpr fun r ↦ (hσ_diff r).continuousAt
  have hℓ_cont : Continuous (Function.uncurry P.runningCost) :=
    continuous_iff_continuousAt.mpr fun r ↦ (hℓ_diff r).continuousAt
  have hg_cont : Continuous P.terminalCost :=
    continuous_iff_continuousAt.mpr fun x ↦ (hg_diff x).continuousAt
  have hb_lip_2 := lip_from_bounded_fderiv P.drift b_x b_u hb_diff hbx_cont hbu_cont hbx_bd hbu_bd
  have hσ_lip_2 :=
    lip_from_bounded_fderiv P.diffusion σ_x σ_u hσ_diff hσx_cont hσu_cont hσx_bd hσu_bd
  have hℓ_lip_2 :=
    lip_from_bounded_fderiv P.runningCost ℓ_x ℓ_u hℓ_diff hℓx_cont hℓu_cont hℓx_bd hℓu_bd
  have hb_gr : ∀ x u, |P.drift x u| ≤ (|P.drift 0 0| + (M : ℝ)) * (1 + |x| + |u|) := by
    intro x u; have h1 := hb_lip_2 x u 0 0; simp only [sub_zero] at h1
    have htri := abs_sub_abs_le_abs_sub (P.drift x u) (P.drift 0 0)
    nlinarith [abs_nonneg (P.drift 0 0), abs_nonneg x, abs_nonneg u, M.coe_nonneg]
  have hσ_gr : ∀ x u, |P.diffusion x u| ≤ (|P.diffusion 0 0| + (M : ℝ)) * (1 + |x| + |u|) := by
    intro x u; have h1 := hσ_lip_2 x u 0 0; simp only [sub_zero] at h1
    have htri := abs_sub_abs_le_abs_sub (P.diffusion x u) (P.diffusion 0 0)
    nlinarith [abs_nonneg (P.diffusion 0 0), abs_nonneg x, abs_nonneg u, M.coe_nonneg]
  have hℓ_gr : ∀ x u, |P.runningCost x u| ≤
      (|P.runningCost 0 0| + 2 * (M : ℝ)) * (1 + x ^ 2 + u ^ 2) := by
    intro x u; have h1 := hℓ_lip_2 x u 0 0; simp only [sub_zero] at h1
    have htri := abs_sub_abs_le_abs_sub (P.runningCost x u) (P.runningCost 0 0)
    have hx2 : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
    have hu2 : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
    nlinarith [abs_nonneg (P.runningCost 0 0), M.coe_nonneg, sq_nonneg x, sq_nonneg u]
  obtain ⟨G_opt, hG_opt_ae, h_opt_ito, hXT_opt_mem⟩ :=
    controlled_state_drift_and_terminal_memLp hb_cont hb_gr sys_opt
  change 0 ≤ ∫ z : ℝ≥0 × C(ℝ≥0, ℝ),
    (b_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * p z.1 z.2 +
      σ_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * q z +
      ℓ_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) *
      (u.process z.1 z.2 - sys_opt.control.process z.1 z.2) ∂μ_trim
  · let δu : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦ u.process t ω - sys_opt.control.process t ω
    have hδu_sm : StronglyMeasurable[wienerFiltration.predictable] (Function.uncurry δu) :=
      u.predictable.measurable.stronglyMeasurable.sub hu_opt_sm
    have hδu_mem : MemLp (Function.uncurry δu) 2 μ_trim := u.memLp.sub sys_opt.control.memLp
    have h_sys : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        ∃ sysε : StrongControlledSystem P,
          (∀ t ω, sysε.control.process t ω = sys_opt.control.process t ω + ε * δu t ω) ∧
          (∀ t ≤ T, ∫ ω, (sysε.state t ω - sys_opt.state t ω) ^ 2 ∂wienerMeasure ≤
            (2 * (T : ℝ) * (M : ℝ) ^ 2 + 2 * (M : ℝ) ^ 2) *
              Real.exp (1 + 2 * (T : ℝ) ^ 2 * (M : ℝ) ^ 2 + 2 * (T : ℝ) * (M : ℝ) ^ 2) *
              (∫ z, δu z.1 z.2 ^ 2 ∂μ_trim) * ε ^ 2) := fun ε hε ↦
      controlled_sde_convex_perturbation hU_conv hb_cont hσ_cont hb_lip_2 hσ_lip_2 hb_gr hσ_gr
        sys_opt hX_opt_sm hu_opt_sm hT u hε
    let C_st : ℝ := (2 * (T : ℝ) * (M : ℝ) ^ 2 + 2 * (M : ℝ) ^ 2) *
      Real.exp (1 + 2 * (T : ℝ) ^ 2 * (M : ℝ) ^ 2 + 2 * (T : ℝ) * (M : ℝ) ^ 2) *
      (∫ z, δu z.1 z.2 ^ 2 ∂μ_trim)
    have hC_st_nn : 0 ≤ C_st := by
      dsimp only [C_st]
      have hint : 0 ≤ ∫ z, δu z.1 z.2 ^ 2 ∂μ_trim := integral_nonneg fun _ ↦ sq_nonneg _
      positivity
    let sysOf : ℝ → StrongControlledSystem P := fun ε ↦
      if h : ε ∈ Set.Ioo (0 : ℝ) 1 then Classical.choose (h_sys ε h) else sys_opt
    have h_sysOf : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (∀ t ω, (sysOf ε).control.process t ω = sys_opt.control.process t ω + ε * δu t ω) ∧
        (∀ t ≤ T, ∫ ω, ((sysOf ε).state t ω - sys_opt.state t ω) ^ 2 ∂wienerMeasure ≤
          C_st * ε ^ 2) := by
      intro ε hε; dsimp only [sysOf]; rw [dite_eq_left_of_eq_true (eq_true hε)]
      exact Classical.choose_spec (h_sys ε hε)
    let I_target : ℝ := ∫ z : ℝ≥0 × C(ℝ≥0, ℝ),
      (b_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * p z.1 z.2 +
        σ_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * q z +
        ℓ_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) * δu z.1 z.2 ∂μ_trim
    let δX : ℝ → ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun ε t ω ↦ (sysOf ε).state t ω - sys_opt.state t ω
    let D_x : ℝ → ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun ε z ↦ δX ε z.1 z.2 / ε
    let D_T : ℝ → C(ℝ≥0, ℝ) → ℝ := fun ε ω ↦ δX ε T ω / ε
    let g_err : ℝ → ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun ε z ↦ |δX ε z.1 z.2| + |ε| * |δu z.1 z.2|
    let g_err_T : ℝ → C(ℝ≥0, ℝ) → ℝ := fun ε ω ↦ |δX ε T ω|
    have h_sq_trim_bd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        ∫ z, δX ε z.1 z.2 ^ 2 ∂μ_trim ≤ (T : ℝ) * C_st * ε ^ 2 := by
      intro ε hε
      have hδX_prod := memLp_of_memLp_trim wienerFiltration.predictable_le_prod
        ((sysOf ε).isSolution.memLp.sub sys_opt.isSolution.memLp)
      have hδX_sm_pred : StronglyMeasurable[wienerFiltration.predictable]
          (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ δX ε z.1 z.2 ^ 2) :=
        ((sysOf ε).isSolution.predictable.sub hX_opt_sm).pow 2
      have htr : ∫ z, δX ε z.1 z.2 ^ 2 ∂μ_trim =
          ∫ z, δX ε z.1 z.2 ^ 2 ∂(μT.prod wienerMeasure) :=
        (integral_trim (μ := μT.prod wienerMeasure) wienerFiltration.predictable_le_prod
          hδX_sm_pred).symm
      have h_int_sq : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ δX ε z.1 z.2 ^ 2)
          (μT.prod wienerMeasure) := hδX_prod.integrable_sq
      rw [htr, integral_prod _ h_int_sq]
      have h_le : ∫ s, ∫ ω, δX ε s ω ^ 2 ∂wienerMeasure ∂μT ≤
          ∫ _, C_st * ε ^ 2 ∂μT := by
        have h_fin : brownianTimeMeasure (Set.Ioc (0 : ℝ≥0) T) ≠ ⊤ := by
          rw [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
            MathFin.ItoIntegralL2.timeMeasure_Ioc]
          exact ENNReal.ofReal_ne_top
        have h_fm : IsFiniteMeasure μT := ⟨by
          simpa only [μT, MathFin.FilteredIto.CommonPredictable.timeMeasureT,
            Measure.restrict_apply_univ] using h_fin.lt_top⟩
        refine integral_mono_ae hδX_prod.integrable_sq.integral_prod_left (integrable_const _) ?_
        filter_upwards [ae_restrict_mem (μ := brownianTimeMeasure)
          (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T))] with s hs
        exact (h_sysOf ε hε).2 s hs.2
      have h_const : ∫ _, C_st * ε ^ 2 ∂μT = (T : ℝ) * (C_st * ε ^ 2) := by
        change ∫ _ in Set.Ioc 0 T, C_st * ε ^ 2 ∂brownianTimeMeasure = _
        rw [setIntegral_const, smul_eq_mul, Measure.real_def,
          show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
          MathFin.ItoIntegralL2.timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
          ENNReal.toReal_ofReal T.coe_nonneg]
      exact (h_le.trans_eq h_const).trans_eq (by ring)
    have hg_int : ∀ ε, Integrable (fun z ↦ g_err ε z ^ 2) μ_trim := fun ε ↦
      (((sysOf ε).isSolution.memLp.sub sys_opt.isSolution.memLp).abs.add
        (hδu_mem.abs.const_mul |ε|)).integrable_sq
    have hg_tend : Tendsto (fun ε ↦ ∫ z, g_err ε z ^ 2 ∂μ_trim) (𝓝[>] 0) (𝓝 0) := by
      have h_env : Tendsto (fun ε : ℝ ↦
          (2 * (T : ℝ) * C_st + 2 * ∫ z, δu z.1 z.2 ^ 2 ∂μ_trim) * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul
          ((continuous_pow 2).tendsto (0 : ℝ))).mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_env
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have h_pt_sq : (fun z ↦ g_err ε z ^ 2) ≤ᵐ[μ_trim]
          fun z ↦ 2 * δX ε z.1 z.2 ^ 2 + 2 * ε ^ 2 * δu z.1 z.2 ^ 2 :=
        ae_of_all _ fun z ↦ by
          dsimp only [g_err]
          nlinarith [sq_nonneg (|δX ε z.1 z.2| - |ε| * |δu z.1 z.2|),
            sq_abs (δX ε z.1 z.2), sq_abs ε, sq_abs (δu z.1 z.2)]
      have h_int_rhs : Integrable (fun z ↦ 2 * δX ε z.1 z.2 ^ 2 + 2 * ε ^ 2 * δu z.1 z.2 ^ 2)
          μ_trim :=
        (((sysOf ε).isSolution.memLp.sub sys_opt.isSolution.memLp).integrable_sq.const_mul 2).add
          (hδu_mem.integrable_sq.const_mul (2 * ε ^ 2))
      have h_mono := integral_mono_ae (hg_int ε) h_int_rhs h_pt_sq
      have h_i1 : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ 2 * δX ε z.1 z.2 ^ 2) μ_trim :=
        ((sysOf ε).isSolution.memLp.sub sys_opt.isSolution.memLp).integrable_sq.const_mul 2
      have h_i2 : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ 2 * ε ^ 2 * δu z.1 z.2 ^ 2) μ_trim :=
        hδu_mem.integrable_sq.const_mul (2 * ε ^ 2)
      have h_add_rhs := integral_add h_i1 h_i2
      rw [h_add_rhs, integral_const_mul, integral_const_mul] at h_mono
      have h_2 := mul_le_mul_of_nonneg_left (h_sq_trim_bd ε hε) (by positivity : 0 ≤ (2 : ℝ))
      linarith [h_mono, h_2, show 2 * ((T : ℝ) * C_st * ε ^ 2) +
          2 * ε ^ 2 * ∫ z, δu z.1 z.2 ^ 2 ∂μ_trim =
        (2 * (T : ℝ) * C_st + 2 * ∫ z, δu z.1 z.2 ^ 2 ∂μ_trim) * ε ^ 2 by ring]
    have hDx_mem : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, MemLp (D_x ε) 2 μ_trim := fun ε _ ↦
      ((sysOf ε).isSolution.memLp.sub sys_opt.isSolution.memLp).const_mul (ε⁻¹) |>.ae_eq
        (ae_of_all _ fun z ↦ by
          dsimp only [D_x, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Function.uncurry]; ring)
    have hDx_bd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∫ z, D_x ε z ^ 2 ∂μ_trim ≤ (T : ℝ) * C_st := by
      intro ε hε
      have h_eq : (fun z ↦ D_x ε z ^ 2) = fun z ↦ ε⁻¹ ^ 2 * δX ε z.1 z.2 ^ 2 := by
        ext z; dsimp only [D_x]; ring
      rw [h_eq, integral_const_mul]
      have hmul := mul_le_mul_of_nonneg_left (h_sq_trim_bd ε hε) (sq_nonneg ε⁻¹)
      have hcancel : ε⁻¹ ^ 2 * ((T : ℝ) * C_st * ε ^ 2) = (T : ℝ) * C_st := by
        field_simp [hε.1.ne']
      exact hmul.trans_eq hcancel
    have h_XT_mem : ∀ ε, MemLp ((sysOf ε).state T) 2 wienerMeasure := fun ε ↦ by
      obtain ⟨_, _, _, hmem⟩ := controlled_state_drift_and_terminal_memLp hb_cont hb_gr (sysOf ε)
      exact hmem
    have hgT_int : ∀ ε, Integrable (fun ω ↦ g_err_T ε ω ^ 2) wienerMeasure := fun ε ↦ by
      have h_eq : (fun ω ↦ g_err_T ε ω ^ 2) = fun ω ↦ δX ε T ω ^ 2 := by
        ext ω; dsimp only [g_err_T]; rw [sq_abs]
      rw [h_eq]
      exact ((h_XT_mem ε).sub hXT_opt_mem).integrable_sq
    have hgT_tend : Tendsto (fun ε ↦ ∫ ω, g_err_T ε ω ^ 2 ∂wienerMeasure) (𝓝[>] 0) (𝓝 0) := by
      have h_env : Tendsto (fun ε : ℝ ↦ C_st * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul
          ((continuous_pow 2).tendsto (0 : ℝ))).mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_env
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have h_eq : (fun ω ↦ g_err_T ε ω ^ 2) = fun ω ↦ δX ε T ω ^ 2 := by
        ext ω; dsimp only [g_err_T]; rw [sq_abs]
      rw [h_eq]
      exact (h_sysOf ε hε).2 T le_rfl
    have hDT_mem : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, MemLp (D_T ε) 2 wienerMeasure := fun ε _ ↦
      ((h_XT_mem ε).sub hXT_opt_mem).const_mul (ε⁻¹) |>.ae_eq
        (ae_of_all _ fun ω ↦ by
          dsimp only [D_T, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; ring)
    have hDT_bd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∫ ω, D_T ε ω ^ 2 ∂wienerMeasure ≤ C_st := by
      intro ε hε
      have h_eq : (fun ω ↦ D_T ε ω ^ 2) = fun ω ↦ ε⁻¹ ^ 2 * δX ε T ω ^ 2 := by
        ext ω; dsimp only [D_T]; ring
      rw [h_eq, integral_const_mul]
      have hmul := mul_le_mul_of_nonneg_left ((h_sysOf ε hε).2 T le_rfl) (sq_nonneg ε⁻¹)
      have hcancel : ε⁻¹ ^ 2 * (C_st * ε ^ 2) = C_st := by field_simp [hε.1.ne']
      exact hmul.trans_eq hcancel
    let seg_avg : (ℝ → ℝ → ℝ) → ℝ → ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun φ_d ε z ↦
      (∫ s in (0 : ℝ)..1,
        φ_d (sys_opt.state z.1 z.2 + s * δX ε z.1 z.2)
          (sys_opt.control.process z.1 z.2 + s * (ε * δu z.1 z.2))) -
        φ_d (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)
    let seg_avg_g : ℝ → C(ℝ≥0, ℝ) → ℝ := fun ε ω ↦
      (∫ s in (0 : ℝ)..1, g_x (sys_opt.state T ω + s * δX ε T ω)) - g_x (sys_opt.state T ω)
    have h_seg_sm : ∀ φ_d : ℝ → ℝ → ℝ, Continuous (Function.uncurry φ_d) → ∀ ε,
        StronglyMeasurable[wienerFiltration.predictable] (seg_avg φ_d ε) := fun φ_d hφc ε ↦
      stronglyMeasurable_seg_avg_pred
        (sysOf ε).isSolution.predictable.measurable.stronglyMeasurable
        hX_opt_sm hu_opt_sm hδu_sm hφc ε
    have h_seg_bd : ∀ φ_d : ℝ → ℝ → ℝ, Continuous (Function.uncurry φ_d) →
        (∀ x u, |φ_d x u| ≤ (M : ℝ)) → ∀ ε z, |seg_avg φ_d ε z| ≤ 2 * (M : ℝ) := by
      intro φ_d hφc hbd ε z
      have hcs : Continuous (fun s : ℝ ↦ φ_d (sys_opt.state z.1 z.2 + s * δX ε z.1 z.2)
          (sys_opt.control.process z.1 z.2 + s * (ε * δu z.1 z.2))) :=
        hφc.comp ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
          (continuous_const.add (continuous_id.mul continuous_const)))
      have h1 := abs_intervalIntegral_le_of_le hcs fun _ _ ↦ hbd _ _
      exact (abs_sub _ _).trans (by
        linarith [h1, hbd (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)])
    have h_seg_lip : ∀ φ_d : ℝ → ℝ → ℝ, Continuous (Function.uncurry φ_d) →
        (∀ x₁ u₁ x₂ u₂, |φ_d x₁ u₁ - φ_d x₂ u₂| ≤ (L : ℝ) * (|x₁ - x₂| + |u₁ - u₂|)) →
        ∀ ε z, |seg_avg φ_d ε z| ≤ (L : ℝ) * |g_err ε z| := by
      intro φ_d hφc hlip ε z
      have hcs : Continuous (fun s : ℝ ↦ φ_d (sys_opt.state z.1 z.2 + s * δX ε z.1 z.2)
          (sys_opt.control.process z.1 z.2 + s * (ε * δu z.1 z.2))) :=
        hφc.comp ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
          (continuous_const.add (continuous_id.mul continuous_const)))
      refine abs_sub_intervalIntegral_le_of_le hcs fun s hs ↦ ?_
      have hl := hlip (sys_opt.state z.1 z.2 + s * δX ε z.1 z.2)
        (sys_opt.control.process z.1 z.2 + s * (ε * δu z.1 z.2))
        (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)
      simp only [add_sub_cancel_left, abs_mul] at hl
      have hs0 : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
      have hge : |g_err ε z| = g_err ε z := abs_of_nonneg (by dsimp [g_err]; positivity)
      rw [hge]; dsimp only [g_err]
      nlinarith [mul_le_mul_of_nonneg_right hs0 (abs_nonneg (δX ε z.1 z.2)),
        mul_le_mul_of_nonneg_right hs0 (mul_nonneg (abs_nonneg ε) (abs_nonneg (δu z.1 z.2))),
        L.coe_nonneg]
    have h_seg_g_sm : ∀ ε, StronglyMeasurable[wienerFiltration T] (seg_avg_g ε) := fun ε ↦
      stronglyMeasurable_seg_avg_T ((sysOf ε).isSolution.predictable.stronglyAdapted T)
        (sys_opt.isSolution.predictable.stronglyAdapted T) hgx_cont
    have h_seg_g_bd : ∀ ε ω, |seg_avg_g ε ω| ≤ 2 * (M : ℝ) := fun ε ω ↦ by
      have hcs : Continuous (fun s : ℝ ↦ g_x (sys_opt.state T ω + s * δX ε T ω)) :=
        hgx_cont.comp (continuous_const.add (continuous_id.mul continuous_const))
      have h1 := abs_intervalIntegral_le_of_le hcs fun _ _ ↦ hgx_bd _
      dsimp only [seg_avg_g]
      exact (abs_sub _ _).trans (by linarith [h1, hgx_bd (sys_opt.state T ω)])
    have h_seg_g_lip : ∀ ε ω, |seg_avg_g ε ω| ≤ (L : ℝ) * |g_err_T ε ω| := fun ε ω ↦ by
      refine abs_sub_intervalIntegral_le_of_le
        (hgx_cont.comp (continuous_const.add (continuous_id.mul continuous_const)))
        fun s hs ↦ ?_
      have hl := hgx_lip (sys_opt.state T ω + s * δX ε T ω) (sys_opt.state T ω)
      simp only [add_sub_cancel_left, abs_mul] at hl
      have hs0 : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
      dsimp only [g_err_T]; rw [abs_abs]
      nlinarith [mul_le_mul_of_nonneg_right hs0 (abs_nonneg (δX ε T ω)), L.coe_nonneg]
    have h_bx_tend : Tendsto (fun ε ↦ ∫ z, p z.1 z.2 * seg_avg b_x ε z * D_x ε z ∂μ_trim)
        (𝓝[>] 0) (𝓝 0) :=
      @tendsto_integral_mul_mul_zero_of_l2 _ wienerFiltration.predictable μ_trim _ _ _ _ _ _ _ _
        hp_mem (by positivity) (mul_nonneg T.coe_nonneg hC_st_nn)
        (fun ε ↦ (h_seg_sm b_x hbx_cont ε).aestronglyMeasurable)
        (h_seg_bd b_x hbx_cont hbx_bd) (h_seg_lip b_x hbx_cont hbx_lip)
        hg_int hg_tend hDx_mem hDx_bd
    have h_σx_tend : Tendsto (fun ε ↦ ∫ z, q z * seg_avg σ_x ε z * D_x ε z ∂μ_trim)
        (𝓝[>] 0) (𝓝 0) :=
      @tendsto_integral_mul_mul_zero_of_l2 _ wienerFiltration.predictable μ_trim _ _ _ _ _ _ _ _
        (Lp.memLp q) (by positivity) (mul_nonneg T.coe_nonneg hC_st_nn)
        (fun ε ↦ (h_seg_sm σ_x hσx_cont ε).aestronglyMeasurable)
        (h_seg_bd σ_x hσx_cont hσx_bd) (h_seg_lip σ_x hσx_cont hσx_lip)
        hg_int hg_tend hDx_mem hDx_bd
    have h_ℓx_tend : Tendsto (fun ε ↦ ∫ z, (1 : ℝ) * seg_avg ℓ_x ε z * D_x ε z ∂μ_trim)
        (𝓝[>] 0) (𝓝 0) :=
      @tendsto_integral_mul_mul_zero_of_l2 _ wienerFiltration.predictable μ_trim _ _ _ _ _ _ _ _
        (memLp_const 1) (by positivity) (mul_nonneg T.coe_nonneg hC_st_nn)
        (fun ε ↦ (h_seg_sm ℓ_x hℓx_cont ε).aestronglyMeasurable)
        (h_seg_bd ℓ_x hℓx_cont hℓx_bd) (h_seg_lip ℓ_x hℓx_cont hℓx_lip)
        hg_int hg_tend hDx_mem hDx_bd
    have h_gx_tend : Tendsto (fun ε ↦ ∫ ω, (1 : ℝ) * seg_avg_g ε ω * D_T ε ω ∂wienerMeasure)
        (𝓝[>] 0) (𝓝 0) :=
      tendsto_integral_mul_mul_zero_of_l2 (memLp_const 1) (by positivity) hC_st_nn
        (fun ε ↦ ((h_seg_g_sm ε).mono (wienerFiltration.le T)).aestronglyMeasurable)
        h_seg_g_bd h_seg_g_lip hgT_int hgT_tend hDT_mem hDT_bd
    have h_bu_tend : Tendsto (fun ε ↦ ∫ z, (p z.1 z.2 * δu z.1 z.2) * seg_avg b_u ε z ∂μ_trim)
        (𝓝[>] 0) (𝓝 0) :=
      @tendsto_integral_mul_zero_of_tendsto_l2 _ wienerFiltration.predictable μ_trim _ _ _ _ _ _
        (hp_mem.integrable_mul hδu_mem) (fun ε ↦ (h_seg_sm b_u hbu_cont ε).aestronglyMeasurable)
        (h_seg_bd b_u hbu_cont hbu_bd) (h_seg_lip b_u hbu_cont hbu_lip) hg_int hg_tend
    have h_σu_tend : Tendsto (fun ε ↦ ∫ z, (q z * δu z.1 z.2) * seg_avg σ_u ε z ∂μ_trim)
        (𝓝[>] 0) (𝓝 0) :=
      @tendsto_integral_mul_zero_of_tendsto_l2 _ wienerFiltration.predictable μ_trim _ _ _ _ _ _
        ((Lp.memLp q).integrable_mul hδu_mem)
        (fun ε ↦ (h_seg_sm σ_u hσu_cont ε).aestronglyMeasurable)
        (h_seg_bd σ_u hσu_cont hσu_bd) (h_seg_lip σ_u hσu_cont hσu_lip) hg_int hg_tend
    have h_ℓu_tend : Tendsto (fun ε ↦ ∫ z, δu z.1 z.2 * seg_avg ℓ_u ε z ∂μ_trim)
        (𝓝[>] 0) (𝓝 0) :=
      @tendsto_integral_mul_zero_of_tendsto_l2 _ wienerFiltration.predictable μ_trim _ _ _ _ _ _
        (hδu_mem.integrable one_le_two) (fun ε ↦ (h_seg_sm ℓ_u hℓu_cont ε).aestronglyMeasurable)
        (h_seg_bd ℓ_u hℓu_cont hℓu_bd) (h_seg_lip ℓ_u hℓu_cont hℓu_lip) hg_int hg_tend
    have h_sum_tend : Tendsto (fun ε ↦ I_target +
        ((∫ z, p z.1 z.2 * seg_avg b_x ε z * D_x ε z ∂μ_trim) +
          (∫ z, (p z.1 z.2 * δu z.1 z.2) * seg_avg b_u ε z ∂μ_trim) +
          (∫ z, q z * seg_avg σ_x ε z * D_x ε z ∂μ_trim) +
          (∫ z, (q z * δu z.1 z.2) * seg_avg σ_u ε z ∂μ_trim) +
          (∫ z, (1 : ℝ) * seg_avg ℓ_x ε z * D_x ε z ∂μ_trim) +
          (∫ z, δu z.1 z.2 * seg_avg ℓ_u ε z ∂μ_trim) +
          (∫ ω, (1 : ℝ) * seg_avg_g ε ω * D_T ε ω ∂wienerMeasure)))
        (𝓝[>] 0) (𝓝 I_target) := by
      have h0 : Tendsto (fun ε ↦
          (∫ z, p z.1 z.2 * seg_avg b_x ε z * D_x ε z ∂μ_trim) +
            (∫ z, (p z.1 z.2 * δu z.1 z.2) * seg_avg b_u ε z ∂μ_trim) +
            (∫ z, q z * seg_avg σ_x ε z * D_x ε z ∂μ_trim) +
            (∫ z, (q z * δu z.1 z.2) * seg_avg σ_u ε z ∂μ_trim) +
            (∫ z, (1 : ℝ) * seg_avg ℓ_x ε z * D_x ε z ∂μ_trim) +
            (∫ z, δu z.1 z.2 * seg_avg ℓ_u ε z ∂μ_trim) +
            (∫ ω, (1 : ℝ) * seg_avg_g ε ω * D_T ε ω ∂wienerMeasure)) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((((((h_bx_tend.add h_bu_tend).add h_σx_tend).add h_σu_tend).add h_ℓx_tend).add
          h_ℓu_tend).add h_gx_tend)
      simpa using tendsto_const_nhds.add h0
    have h_quot_nn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ I_target +
        ((∫ z, p z.1 z.2 * seg_avg b_x ε z * D_x ε z ∂μ_trim) +
          (∫ z, (p z.1 z.2 * δu z.1 z.2) * seg_avg b_u ε z ∂μ_trim) +
          (∫ z, q z * seg_avg σ_x ε z * D_x ε z ∂μ_trim) +
          (∫ z, (q z * δu z.1 z.2) * seg_avg σ_u ε z ∂μ_trim) +
          (∫ z, (1 : ℝ) * seg_avg ℓ_x ε z * D_x ε z ∂μ_trim) +
          (∫ z, δu z.1 z.2 * seg_avg ℓ_u ε z ∂μ_trim) +
          (∫ ω, (1 : ℝ) * seg_avg_g ε ω * D_T ε ω ∂wienerMeasure)) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      obtain ⟨Gε, hGε_ae, hε_ito, hXTε_mem⟩ :=
        controlled_state_drift_and_terminal_memLp hb_cont hb_gr (sysOf ε)
      have hdual := stochastic_duality_diff_identity le_rfl hadj hp_pred
        hbx_cont hσx_cont hℓx_cont (Cb_x := (M : ℝ)) (Cσ_x := (M : ℝ))
        (Cℓ_x := (M : ℝ)) hbx_bd hσx_bd
        (fun x v ↦ by
          have h1 := hℓx_bd x v
          nlinarith [M.coe_nonneg, abs_nonneg x, abs_nonneg v])
        Gε G_opt (sysOf ε).diffusionIntegrand sys_opt.diffusionIntegrand
        (sysOf ε).isSolution.predictable sys_opt.isSolution.predictable hε_ito h_opt_ito
      have h_eq_quot : (expectedHorizonCost wienerMeasure T P.runningCost P.terminalCost
            (sysOf ε).state (sysOf ε).control.process -
          expectedHorizonCost wienerMeasure T P.runningCost P.terminalCost
            sys_opt.state sys_opt.control.process) / ε = I_target +
          ((∫ z, p z.1 z.2 * seg_avg b_x ε z * D_x ε z ∂μ_trim) +
            (∫ z, (p z.1 z.2 * δu z.1 z.2) * seg_avg b_u ε z ∂μ_trim) +
            (∫ z, q z * seg_avg σ_x ε z * D_x ε z ∂μ_trim) +
            (∫ z, (q z * δu z.1 z.2) * seg_avg σ_u ε z ∂μ_trim) +
            (∫ z, (1 : ℝ) * seg_avg ℓ_x ε z * D_x ε z ∂μ_trim) +
            (∫ z, δu z.1 z.2 * seg_avg ℓ_u ε z ∂μ_trim) +
            (∫ ω, (1 : ℝ) * seg_avg_g ε ω * D_T ε ω ∂wienerMeasure)) := by
        have h_ell_ε := quad_cost_comp_integrable (T := T) hℓ_cont hℓ_gr
          (sysOf ε).isSolution.predictable.measurable.stronglyMeasurable
          (sysOf ε).control.predictable.measurable.stronglyMeasurable
          (sysOf ε).isSolution.memLp (sysOf ε).control.memLp
        have h_ell_opt := quad_cost_comp_integrable (T := T) hℓ_cont hℓ_gr
          hX_opt_sm hu_opt_sm sys_opt.isSolution.memLp sys_opt.control.memLp
        have hg_gr : ∀ x, |P.terminalCost x| ≤ (|P.terminalCost 0| + (M : ℝ)) * (1 + |x|) := by
          intro x
          have hs := segment_diff_1d_of_hasDerivAt P.terminalCost g_x hg_diff hgx_cont 0 x
          rw [zero_add] at hs
          have hi : |∫ s in (0 : ℝ)..1, g_x (0 + s * x)| ≤ (M : ℝ) :=
            abs_intervalIntegral_le_of_le (C := (M : ℝ))
              (hgx_cont.comp (continuous_const.add (continuous_id.mul continuous_const)))
              fun _ _ ↦ hgx_bd _
          calc |P.terminalCost x|
              ≤ |P.terminalCost 0| + |P.terminalCost x - P.terminalCost 0| := by
                  linarith [abs_sub_abs_le_abs_sub (P.terminalCost x) (P.terminalCost 0)]
            _ = |P.terminalCost 0| + |∫ s in (0 : ℝ)..1, g_x (0 + s * x)| * |x| := by
                  rw [hs, abs_mul]
            _ ≤ |P.terminalCost 0| + (M : ℝ) * |x| := by gcongr
            _ ≤ (|P.terminalCost 0| + (M : ℝ)) * (1 + |x|) := by
                  nlinarith [abs_nonneg (P.terminalCost 0), abs_nonneg x, M.coe_nonneg]
        have hg_ε_int : Integrable (fun ω ↦ P.terminalCost ((sysOf ε).state T ω)) wienerMeasure :=
          (((integrable_const (1 : ℝ)).add ((hXTε_mem.abs).integrable one_le_two)).const_mul
            (|P.terminalCost 0| + (M : ℝ))).mono'
            ((hg_cont.measurable.comp
              ((sysOf ε).isSolution.predictable.stronglyAdapted T).measurable).mono
              (wienerFiltration.le T) le_rfl).stronglyMeasurable.aestronglyMeasurable
            (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_gr _)
        have hg_opt_int : Integrable (fun ω ↦ P.terminalCost (sys_opt.state T ω)) wienerMeasure :=
          (((integrable_const (1 : ℝ)).add (hXT_opt_mem.abs.integrable one_le_two)).const_mul
            (|P.terminalCost 0| + (M : ℝ))).mono'
            ((hg_cont.measurable.comp
              (sys_opt.isSolution.predictable.stronglyAdapted T).measurable).mono
              (wienerFiltration.le T) le_rfl).stronglyMeasurable.aestronglyMeasurable
            (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_gr _)
        rw [expectedHorizonCost_eq_prod hℓ_cont hℓ_gr (sysOf ε),
          expectedHorizonCost_eq_prod hℓ_cont hℓ_gr sys_opt]
        have h_ℓ_sub_prod : (∫ s in Set.Ioc 0 T,
              ∫ ω, P.runningCost ((sysOf ε).state s ω) ((sysOf ε).control.process s ω)
                ∂wienerMeasure ∂brownianTimeMeasure) -
            (∫ s in Set.Ioc 0 T,
              ∫ ω, P.runningCost (sys_opt.state s ω) (sys_opt.control.process s ω)
                ∂wienerMeasure ∂brownianTimeMeasure) =
            ∫ z, (P.runningCost ((sysOf ε).state z.1 z.2) ((sysOf ε).control.process z.1 z.2) -
              P.runningCost (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2))
              ∂(μT.prod wienerMeasure) := by
          have h1 := integral_prod
            (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
              P.runningCost ((sysOf ε).state z.1 z.2) ((sysOf ε).control.process z.1 z.2))
            h_ell_ε
          have h2 := integral_prod
            (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
              P.runningCost (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2))
            h_ell_opt
          change (∫ s, ∫ ω, P.runningCost ((sysOf ε).state s ω) ((sysOf ε).control.process s ω)
                ∂wienerMeasure ∂μT) -
              (∫ s, ∫ ω, P.runningCost (sys_opt.state s ω) (sys_opt.control.process s ω)
                ∂wienerMeasure ∂μT) = _
          rw [← h1, ← h2, ← integral_sub h_ell_ε h_ell_opt]
        have h_g_sub_int : (∫ ω, P.terminalCost ((sysOf ε).state T ω) ∂wienerMeasure) -
            (∫ ω, P.terminalCost (sys_opt.state T ω) ∂wienerMeasure) =
            ∫ ω, (P.terminalCost ((sysOf ε).state T ω) -
              P.terminalCost (sys_opt.state T ω)) ∂wienerMeasure :=
          (integral_sub hg_ε_int hg_opt_int).symm
        have hp_bx_m : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
            b_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX ε z.1 z.2)
            2 μ_trim :=
          (((sysOf ε).isSolution.memLp.sub sys_opt.isSolution.memLp).abs.const_mul
            (M : ℝ)).mono'
            (((hbx_cont.measurable.comp (hX_opt_sm.measurable.prodMk hu_opt_sm.measurable)).mul
              ((sysOf ε).isSolution.predictable.measurable.sub
                sys_opt.isSolution.predictable.measurable)).stronglyMeasurable.aestronglyMeasurable)
            (ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (hbx_bd _ _) (abs_nonneg _))
        have hq_σx_m : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
            σ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX ε z.1 z.2)
            2 μ_trim :=
          (((sysOf ε).isSolution.memLp.sub sys_opt.isSolution.memLp).abs.const_mul
            (M : ℝ)).mono'
            (((hσx_cont.measurable.comp (hX_opt_sm.measurable.prodMk hu_opt_sm.measurable)).mul
              ((sysOf ε).isSolution.predictable.measurable.sub
                sys_opt.isSolution.predictable.measurable)).stronglyMeasurable.aestronglyMeasurable)
            (ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (hσx_bd _ _) (abs_nonneg _))
        have hℓx_m := quad_growth_comp_memLp (C := (M : ℝ)) hℓx_cont
          (fun x v ↦ by
            have h1 := hℓx_bd x v
            have h2 : 0 ≤ (M : ℝ) * (|x| + |v|) :=
              mul_nonneg M.coe_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg v))
            linarith)
          hX_opt_sm hu_opt_sm sys_opt.isSolution.memLp sys_opt.control.memLp
        have hp1 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod hp_mem).integrable_mul
          (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
            ((Lp.memLp (Gε - G_opt)).sub hp_bx_m))
        have hp2 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
            (Lp.memLp q)).integrable_mul
          (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
            ((Lp.memLp ((sysOf ε).diffusionIntegrand - sys_opt.diffusionIntegrand)).sub hq_σx_m))
        have hp3 := (memLp_of_memLp_trim wienerFiltration.predictable_le_prod hℓx_m).integrable_mul
          (memLp_of_memLp_trim wienerFiltration.predictable_le_prod
            ((sysOf ε).isSolution.memLp.sub sys_opt.isSolution.memLp))
        have h_d_int := (hp1.add hp2).sub hp3
        have h_duality_prod : ∫ ω, g_x (sys_opt.state T ω) * δX ε T ω ∂wienerMeasure =
            ∫ z : ℝ≥0 × C(ℝ≥0, ℝ),
              (p z.1 z.2 * ((Gε - G_opt) z -
                  b_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX ε z.1 z.2) +
                q z * (((sysOf ε).diffusionIntegrand - sys_opt.diffusionIntegrand) z -
                  σ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX ε z.1 z.2) -
                ℓ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX ε z.1 z.2)
              ∂(μT.prod wienerMeasure) := by
          have h_term_p : ∫ ω, g_x (sys_opt.state T ω) * δX ε T ω ∂wienerMeasure =
              ∫ ω, ((sysOf ε).state T ω - sys_opt.state T ω) * p T ω ∂wienerMeasure := by
            refine integral_congr_ae ?_
            filter_upwards [hadj.terminal_ae] with ω hTω
            have hTω' : p T ω = g_x (sys_opt.state T ω) := hTω
            dsimp only [δX]; rw [hTω', mul_comm]
          rw [h_term_p, hdual]
          exact (integral_prod _ h_d_int).symm
        have h_eq_prod_integrals :
            (∫ z, (P.runningCost ((sysOf ε).state z.1 z.2) ((sysOf ε).control.process z.1 z.2) -
                P.runningCost (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2))
                ∂(μT.prod wienerMeasure)) +
              (∫ ω, (P.terminalCost ((sysOf ε).state T ω) -
                P.terminalCost (sys_opt.state T ω)) ∂wienerMeasure) =
            ε * (I_target +
              ((∫ z, p z.1 z.2 * seg_avg b_x ε z * D_x ε z ∂μ_trim) +
                (∫ z, (p z.1 z.2 * δu z.1 z.2) * seg_avg b_u ε z ∂μ_trim) +
                (∫ z, q z * seg_avg σ_x ε z * D_x ε z ∂μ_trim) +
                (∫ z, (q z * δu z.1 z.2) * seg_avg σ_u ε z ∂μ_trim) +
                (∫ z, (1 : ℝ) * seg_avg ℓ_x ε z * D_x ε z ∂μ_trim) +
                (∫ z, δu z.1 z.2 * seg_avg ℓ_u ε z ∂μ_trim) +
                (∫ ω, (1 : ℝ) * seg_avg_g ε ω * D_T ε ω ∂wienerMeasure))) := by
          have hg_term_eq : (∫ ω, (P.terminalCost ((sysOf ε).state T ω) -
                P.terminalCost (sys_opt.state T ω)) ∂wienerMeasure) -
              ∫ ω, g_x (sys_opt.state T ω) * δX ε T ω ∂wienerMeasure =
              ε * ∫ ω, (1 : ℝ) * seg_avg_g ε ω * D_T ε ω ∂wienerMeasure := by
            have h_g_dx_int : Integrable
                (fun ω ↦ g_x (sys_opt.state T ω) * δX ε T ω) wienerMeasure := by
              have h1 : MemLp (fun ω ↦ g_x (sys_opt.state T ω)) 2 wienerMeasure :=
                (memLp_const (M : ℝ)).mono'
                  ((hgx_cont.measurable.comp
                    (sys_opt.isSolution.predictable.stronglyAdapted T).measurable).mono
                    (wienerFiltration.le T) le_rfl).stronglyMeasurable.aestronglyMeasurable
                  (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hgx_bd _)
              exact h1.integrable_mul ((h_XT_mem ε).sub hXT_opt_mem)
            have h_dt_int : Integrable
                (fun ω ↦ (1 : ℝ) * seg_avg_g ε ω * D_T ε ω) wienerMeasure := by
              have h_m_raw : MemLp (seg_avg_g ε) 2 wienerMeasure :=
                (memLp_const (2 * (M : ℝ))).mono'
                  ((h_seg_g_sm ε).mono (wienerFiltration.le T)).aestronglyMeasurable
                  (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact h_seg_g_bd ε ω)
              have h_m : MemLp (fun ω ↦ (1 : ℝ) * seg_avg_g ε ω) 2 wienerMeasure :=
                h_m_raw.const_mul (1 : ℝ)
              exact h_m.integrable_mul (hDT_mem ε hε)
            have h_sub_eq := integral_sub (hg_ε_int.sub hg_opt_int) h_g_dx_int
            have h_cm_eq := integral_const_mul (μ := wienerMeasure) ε
              (fun ω ↦ (1 : ℝ) * seg_avg_g ε ω * D_T ε ω)
            dsimp only [Pi.sub_apply] at h_sub_eq
            rw [← h_sub_eq, ← h_cm_eq]
            refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
            dsimp only
            have h_seg1 := segment_diff_1d_of_hasDerivAt P.terminalCost g_x hg_diff hgx_cont
              (sys_opt.state T ω) (δX ε T ω)
            rw [show sys_opt.state T ω + δX ε T ω = (sysOf ε).state T ω by dsimp only [δX]; ring]
              at h_seg1
            rw [h_seg1]
            dsimp only [seg_avg_g, D_T]
            rw [one_mul, mul_left_comm ε _ (δX ε T ω / ε), mul_div_cancel₀ _ hε.1.ne']
            ring
          have h_trim_part :
              (∫ z, (P.runningCost ((sysOf ε).state z.1 z.2) ((sysOf ε).control.process z.1 z.2) -
                  P.runningCost (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2))
                  ∂(μT.prod wienerMeasure)) +
                ∫ ω, g_x (sys_opt.state T ω) * δX ε T ω ∂wienerMeasure =
              ε * (I_target +
                ((∫ z, p z.1 z.2 * seg_avg b_x ε z * D_x ε z ∂μ_trim) +
                  (∫ z, (p z.1 z.2 * δu z.1 z.2) * seg_avg b_u ε z ∂μ_trim) +
                  (∫ z, q z * seg_avg σ_x ε z * D_x ε z ∂μ_trim) +
                  (∫ z, (q z * δu z.1 z.2) * seg_avg σ_u ε z ∂μ_trim) +
                  (∫ z, (1 : ℝ) * seg_avg ℓ_x ε z * D_x ε z ∂μ_trim) +
                  (∫ z, δu z.1 z.2 * seg_avg ℓ_u ε z ∂μ_trim))) := by
            rw [h_duality_prod]
            have h_duality_trim :
                (∫ z, (P.runningCost ((sysOf ε).state z.1 z.2) ((sysOf ε).control.process z.1 z.2) -
                    P.runningCost (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2))
                    ∂(μT.prod wienerMeasure)) +
                ∫ z, (p z.1 z.2 * ((Gε - G_opt) z -
                      b_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) *
                        δX ε z.1 z.2) +
                    q z * (((sysOf ε).diffusionIntegrand - sys_opt.diffusionIntegrand) z -
                      σ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) *
                        δX ε z.1 z.2) -
                    ℓ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * δX ε z.1 z.2)
                  ∂(μT.prod wienerMeasure) =
                ∫ z, ((P.runningCost ((sysOf ε).state z.1 z.2) ((sysOf ε).control.process z.1 z.2) -
                    P.runningCost (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) +
                  (p z.1 z.2 * ((Gε - G_opt) z -
                        b_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) *
                          δX ε z.1 z.2) +
                      q z * (((sysOf ε).diffusionIntegrand - sys_opt.diffusionIntegrand) z -
                        σ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) *
                          δX ε z.1 z.2) -
                      ℓ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) *
                        δX ε z.1 z.2))
                  ∂μ_trim := by
              have h_ell_sub_trim : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
                  P.runningCost ((sysOf ε).state z.1 z.2) ((sysOf ε).control.process z.1 z.2) -
                  P.runningCost (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2))
                  (μT.prod wienerMeasure) := h_ell_ε.sub h_ell_opt
              have h_sm_tot : StronglyMeasurable[wienerFiltration.predictable]
                  (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
                    (P.runningCost ((sysOf ε).state z.1 z.2) ((sysOf ε).control.process z.1 z.2) -
                      P.runningCost (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) +
                    (p z.1 z.2 * ((Gε - G_opt) z -
                          b_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) *
                            δX ε z.1 z.2) +
                        q z * (((sysOf ε).diffusionIntegrand - sys_opt.diffusionIntegrand) z -
                          σ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) *
                            δX ε z.1 z.2) -
                        ℓ_x (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) *
                          δX ε z.1 z.2)) := by
                have hXε_sm := (sysOf ε).isSolution.predictable.measurable.stronglyMeasurable
                have huε_sm := (sysOf ε).control.predictable.measurable.stronglyMeasurable
                have h_ell_sm : StronglyMeasurable[wienerFiltration.predictable]
                    (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
                      P.runningCost ((sysOf ε).state z.1 z.2) ((sysOf ε).control.process z.1 z.2) -
                        P.runningCost (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) :=
                  ((hℓ_cont.measurable.comp (hXε_sm.measurable.prodMk huε_sm.measurable)).sub
                    (hℓ_cont.measurable.comp
                      (hX_opt_sm.measurable.prodMk hu_opt_sm.measurable))).stronglyMeasurable
                have hd1 := hp_pred.measurable.stronglyMeasurable.mul
                  ((Lp.stronglyMeasurable (Gε - G_opt)).sub
                    (((hbx_cont.measurable.comp
                        (hX_opt_sm.measurable.prodMk hu_opt_sm.measurable)).mul
                      (hXε_sm.measurable.sub hX_opt_sm.measurable)).stronglyMeasurable))
                have hd2 := (Lp.stronglyMeasurable q).mul
                  ((Lp.stronglyMeasurable
                      ((sysOf ε).diffusionIntegrand - sys_opt.diffusionIntegrand)).sub
                    (((hσx_cont.measurable.comp
                        (hX_opt_sm.measurable.prodMk hu_opt_sm.measurable)).mul
                      (hXε_sm.measurable.sub hX_opt_sm.measurable)).stronglyMeasurable))
                have hd3 := ((hℓx_cont.measurable.comp
                    (hX_opt_sm.measurable.prodMk hu_opt_sm.measurable)).mul
                  (hXε_sm.measurable.sub hX_opt_sm.measurable)).stronglyMeasurable
                exact h_ell_sm.add ((hd1.add hd2).sub hd3)
              have h_add_eq := integral_add h_ell_sub_trim h_d_int
              dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.uncurry] at h_add_eq
              have h_tr_eq := integral_trim (μ := μT.prod wienerMeasure)
                wienerFiltration.predictable_le_prod h_sm_tot
              exact h_add_eq.symm.trans h_tr_eq
            rw [h_duality_trim]
            have h_itarg_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
                (b_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * p z.1 z.2 +
                  σ_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * q z +
                  ℓ_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) * δu z.1 z.2)
                μ_trim := by
              have hbu_p : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
                  b_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * p z.1 z.2)
                  2 μ_trim :=
                (hp_mem.abs.const_mul (M : ℝ)).mono'
                  (((hbu_cont.measurable.comp
                      (hX_opt_sm.measurable.prodMk hu_opt_sm.measurable)).mul
                    hp_pred.measurable).stronglyMeasurable.aestronglyMeasurable)
                  (ae_of_all _ fun z ↦ by
                    rw [Real.norm_eq_abs, abs_mul]
                    exact mul_le_mul_of_nonneg_right (hbu_bd _ _) (abs_nonneg _))
              have hσu_q : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
                  σ_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * q z) 2 μ_trim :=
                ((Lp.memLp q).abs.const_mul (M : ℝ)).mono'
                  (((hσu_cont.measurable.comp
                      (hX_opt_sm.measurable.prodMk hu_opt_sm.measurable)).mul
                    (Lp.stronglyMeasurable q).measurable).stronglyMeasurable.aestronglyMeasurable)
                  (ae_of_all _ fun z ↦ by
                    rw [Real.norm_eq_abs, abs_mul]
                    exact mul_le_mul_of_nonneg_right (hσu_bd _ _) (abs_nonneg _))
              have hℓu_m : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
                  ℓ_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) 2 μ_trim :=
                (memLp_const (M : ℝ)).mono'
                  (hℓu_cont.measurable.comp
                    (hX_opt_sm.measurable.prodMk
                      hu_opt_sm.measurable)).stronglyMeasurable.aestronglyMeasurable
                  (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hℓu_bd _ _)
              exact ((hbu_p.add hσu_q).add hℓu_m).integrable_mul hδu_mem
            have mk_seg_x_int : ∀ {Q : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ} (hQ : MemLp Q 2 μ_trim)
                {φ_d : ℝ → ℝ → ℝ} (hφc : Continuous (Function.uncurry φ_d))
                (hbd : ∀ x v, |φ_d x v| ≤ (M : ℝ)),
                Integrable (fun z ↦ Q z * seg_avg φ_d ε z * D_x ε z) μ_trim := by
              intro Q hQ φ_d hφc hbd
              have h1 : MemLp (fun z ↦ Q z * seg_avg φ_d ε z) 2 μ_trim :=
                (hQ.abs.const_mul (2 * (M : ℝ))).mono'
                  (hQ.aestronglyMeasurable.mul (h_seg_sm φ_d hφc ε).aestronglyMeasurable)
                  (ae_of_all _ fun z ↦ by
                    rw [Real.norm_eq_abs, abs_mul, mul_comm]
                    exact mul_le_mul_of_nonneg_right (h_seg_bd φ_d hφc hbd ε z) (abs_nonneg _))
              exact h1.integrable_mul (hDx_mem ε hε)
            have mk_seg_u_int : ∀ {W : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ} (hW : Integrable W μ_trim)
                {φ_d : ℝ → ℝ → ℝ} (hφc : Continuous (Function.uncurry φ_d))
                (hbd : ∀ x v, |φ_d x v| ≤ (M : ℝ)),
                Integrable (fun z ↦ W z * seg_avg φ_d ε z) μ_trim := by
              intro W hW φ_d hφc hbd
              exact (hW.abs.const_mul (2 * (M : ℝ))).mono'
                (hW.aestronglyMeasurable.mul (h_seg_sm φ_d hφc ε).aestronglyMeasurable)
                (ae_of_all _ fun z ↦ by
                  rw [Real.norm_eq_abs, abs_mul, mul_comm]
                  exact mul_le_mul_of_nonneg_right (h_seg_bd φ_d hφc hbd ε z) (abs_nonneg _))
            have hi1 : Integrable (fun z ↦ p z.1 z.2 * seg_avg b_x ε z * D_x ε z) μ_trim :=
              mk_seg_x_int hp_mem hbx_cont hbx_bd
            have hi2 : Integrable (fun z ↦ (p z.1 z.2 * δu z.1 z.2) * seg_avg b_u ε z) μ_trim :=
              mk_seg_u_int (hp_mem.integrable_mul hδu_mem) hbu_cont hbu_bd
            have hi3 : Integrable (fun z ↦ q z * seg_avg σ_x ε z * D_x ε z) μ_trim :=
              mk_seg_x_int (Lp.memLp q) hσx_cont hσx_bd
            have hi4 : Integrable (fun z ↦ (q z * δu z.1 z.2) * seg_avg σ_u ε z) μ_trim :=
              mk_seg_u_int ((Lp.memLp q).integrable_mul hδu_mem) hσu_cont hσu_bd
            have hi5 : Integrable (fun z ↦ (1 : ℝ) * seg_avg ℓ_x ε z * D_x ε z) μ_trim :=
              mk_seg_x_int (memLp_const 1) hℓx_cont hℓx_bd
            have hi6 : Integrable (fun z ↦ δu z.1 z.2 * seg_avg ℓ_u ε z) μ_trim :=
              mk_seg_u_int (hδu_mem.integrable one_le_two) hℓu_cont hℓu_bd
            have h_rhs_comb : ε * (I_target +
                  ((∫ z, p z.1 z.2 * seg_avg b_x ε z * D_x ε z ∂μ_trim) +
                    (∫ z, (p z.1 z.2 * δu z.1 z.2) * seg_avg b_u ε z ∂μ_trim) +
                    (∫ z, q z * seg_avg σ_x ε z * D_x ε z ∂μ_trim) +
                    (∫ z, (q z * δu z.1 z.2) * seg_avg σ_u ε z ∂μ_trim) +
                    (∫ z, (1 : ℝ) * seg_avg ℓ_x ε z * D_x ε z ∂μ_trim) +
                    (∫ z, δu z.1 z.2 * seg_avg ℓ_u ε z ∂μ_trim))) =
                ∫ z, ε * ((b_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) *
                      p z.1 z.2 +
                    σ_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * q z +
                    ℓ_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) * δu z.1 z.2 +
                  (p z.1 z.2 * seg_avg b_x ε z * D_x ε z +
                    (p z.1 z.2 * δu z.1 z.2) * seg_avg b_u ε z +
                    q z * seg_avg σ_x ε z * D_x ε z +
                    (q z * δu z.1 z.2) * seg_avg σ_u ε z +
                    (1 : ℝ) * seg_avg ℓ_x ε z * D_x ε z +
                    δu z.1 z.2 * seg_avg ℓ_u ε z)) ∂μ_trim := by
              rw [integral_const_mul]
              congr 1
              symm
              have h_sum_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
                  p z.1 z.2 * seg_avg b_x ε z * D_x ε z + p z.1 z.2 * δu z.1 z.2 * seg_avg b_u ε z +
                  q z * seg_avg σ_x ε z * D_x ε z + q z * δu z.1 z.2 * seg_avg σ_u ε z +
                  (1 : ℝ) * seg_avg ℓ_x ε z * D_x ε z + δu z.1 z.2 * seg_avg ℓ_u ε z) μ_trim :=
                ((((hi1.add hi2).add hi3).add hi4).add hi5).add hi6
              have ha0 := integral_add h_itarg_int h_sum_int
              have ha1 := integral_add ((((hi1.add hi2).add hi3).add hi4).add hi5) hi6
              have ha2 := integral_add (((hi1.add hi2).add hi3).add hi4) hi5
              have ha3 := integral_add ((hi1.add hi2).add hi3) hi4
              have ha4 := integral_add (hi1.add hi2) hi3
              have ha5 := integral_add hi1 hi2
              dsimp only [Pi.add_apply] at ha0 ha1 ha2 ha3 ha4 ha5
              rw [ha0, ha1, ha2, ha3, ha4, ha5]
            rw [h_rhs_comb]
            refine integral_congr_ae ?_
            filter_upwards [hGε_ae, hG_opt_ae, (sysOf ε).isSolution.diffusion,
              sys_opt.isSolution.diffusion, Lp.coeFn_sub Gε G_opt,
              Lp.coeFn_sub (sysOf ε).diffusionIntegrand sys_opt.diffusionIntegrand]
              with z hGε hGo hHε hHo hGd hHd
            have hHε' : ((sysOf ε).diffusionIntegrand :
                PredictableL2 wienerMeasure wienerFiltration T) z =
                P.diffusion ((sysOf ε).state z.1 z.2) ((sysOf ε).control.process z.1 z.2) := hHε
            have hHo' : (sys_opt.diffusionIntegrand :
                PredictableL2 wienerMeasure wienerFiltration T) z =
                P.diffusion (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) := hHo
            have h_x_sum : sys_opt.state z.1 z.2 + δX ε z.1 z.2 = (sysOf ε).state z.1 z.2 := by
              dsimp only [δX]; ring
            have h_u_sum : sys_opt.control.process z.1 z.2 + ε * δu z.1 z.2 =
                (sysOf ε).control.process z.1 z.2 := ((h_sysOf ε hε).1 z.1 z.2).symm
            have h_sb := segment_diff_of_hasFDerivAt P.drift b_x b_u hb_diff hbx_cont hbu_cont
              (sys_opt.state z.1 z.2) (δX ε z.1 z.2) (sys_opt.control.process z.1 z.2)
              (ε * δu z.1 z.2)
            have h_sσ := segment_diff_of_hasFDerivAt P.diffusion σ_x σ_u hσ_diff hσx_cont hσu_cont
              (sys_opt.state z.1 z.2) (δX ε z.1 z.2) (sys_opt.control.process z.1 z.2)
              (ε * δu z.1 z.2)
            have h_sℓ := segment_diff_of_hasFDerivAt P.runningCost ℓ_x ℓ_u hℓ_diff hℓx_cont hℓu_cont
              (sys_opt.state z.1 z.2) (δX ε z.1 z.2) (sys_opt.control.process z.1 z.2)
              (ε * δu z.1 z.2)
            rw [h_x_sum, h_u_sum] at h_sb h_sσ h_sℓ
            rw [show (Gε - G_opt) z = Gε z - G_opt z from hGd,
              show ((sysOf ε).diffusionIntegrand - sys_opt.diffusionIntegrand) z =
                (sysOf ε).diffusionIntegrand z - sys_opt.diffusionIntegrand z from hHd,
              hGε, hGo, hHε', hHo', h_sb, h_sσ, h_sℓ]
            dsimp only [seg_avg, D_x]
            have hc1 : ∀ a : ℝ, ε * (a * (δX ε z.1 z.2 / ε)) = a * δX ε z.1 z.2 := fun a ↦ by
              field_simp [hε.1.ne']
            simp only [mul_add, ← mul_assoc, hc1]
            ring
          linarith [hg_term_eq, h_trim_part]
        rw [add_sub_add_comm, h_ℓ_sub_prod, h_g_sub_int, h_eq_prod_integrals]
        have hε_ne : ε ≠ 0 := hε.1.ne'
        field_simp [hε_ne]
      rw [← h_eq_quot]
      exact div_nonneg (sub_nonneg.mpr (hopt (sysOf ε))) hε.1.le
    exact ge_of_tendsto h_sum_tend h_quot_nn

/-- **16.14 Necessary Stochastic Maximum Principle (convex control set, [bismut1978]).** For a
`C^{1,1}` controlled Wiener SDE problem with convex admissible control set `U_set`, if `sys_opt` is
optimal among all `StrongControlledSystem P` and admits an adjoint BSDE solution
`(p, q, β, p₀)`, then almost everywhere on `(0, T] × Ω`,
`(b_u(X*_t, u*_t) p_t + σ_u(X*_t, u*_t) q_t + ℓ_u(X*_t, u*_t))(v - u*_t) ≥ 0`
for every `v ∈ U_set`. This differs from [bismut1978] by establishing the variational inequality
directly via `L²` convex perturbations and dominated segment-FTC convergence on `wienerMeasure`. -/
@[main_result, cite bismut1978 "Section 4, Necessary Stochastic Maximum Principle"
  (relation := adapted)]
theorem necessary_stochastic_maximum_principle_convex
    {T : ℝ≥0} {U_set : Set ℝ} {P : StochasticControlProblem T U_set}
    (hU_conv : Convex ℝ U_set)
    (b_x b_u σ_x σ_u ℓ_x ℓ_u : ℝ → ℝ → ℝ) (g_x : ℝ → ℝ)
    (hb_diff : ∀ q : ℝ × ℝ, HasFDerivAt (Function.uncurry P.drift)
      (b_x q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        b_u q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q)
    (hσ_diff : ∀ q : ℝ × ℝ, HasFDerivAt (Function.uncurry P.diffusion)
      (σ_x q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        σ_u q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q)
    (hℓ_diff : ∀ q : ℝ × ℝ, HasFDerivAt (Function.uncurry P.runningCost)
      (ℓ_x q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ℓ_u q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q)
    (hg_diff : ∀ x, HasDerivAt P.terminalCost (g_x x) x)
    (hbx_cont : Continuous (Function.uncurry b_x)) (hbu_cont : Continuous (Function.uncurry b_u))
    (hσx_cont : Continuous (Function.uncurry σ_x)) (hσu_cont : Continuous (Function.uncurry σ_u))
    (hℓx_cont : Continuous (Function.uncurry ℓ_x)) (hℓu_cont : Continuous (Function.uncurry ℓ_u))
    (hgx_cont : Continuous g_x)
    {M L : ℝ≥0}
    (hbx_bd : ∀ x u, |b_x x u| ≤ (M : ℝ)) (hbu_bd : ∀ x u, |b_u x u| ≤ (M : ℝ))
    (hσx_bd : ∀ x u, |σ_x x u| ≤ (M : ℝ)) (hσu_bd : ∀ x u, |σ_u x u| ≤ (M : ℝ))
    (hℓx_bd : ∀ x u, |ℓ_x x u| ≤ (M : ℝ)) (hℓu_bd : ∀ x u, |ℓ_u x u| ≤ (M : ℝ))
    (hgx_bd : ∀ x, |g_x x| ≤ (M : ℝ))
    (hbx_lip : ∀ x₁ u₁ x₂ u₂, |b_x x₁ u₁ - b_x x₂ u₂| ≤ (L : ℝ) * (|x₁ - x₂| + |u₁ - u₂|))
    (hbu_lip : ∀ x₁ u₁ x₂ u₂, |b_u x₁ u₁ - b_u x₂ u₂| ≤ (L : ℝ) * (|x₁ - x₂| + |u₁ - u₂|))
    (hσx_lip : ∀ x₁ u₁ x₂ u₂, |σ_x x₁ u₁ - σ_x x₂ u₂| ≤ (L : ℝ) * (|x₁ - x₂| + |u₁ - u₂|))
    (hσu_lip : ∀ x₁ u₁ x₂ u₂, |σ_u x₁ u₁ - σ_u x₂ u₂| ≤ (L : ℝ) * (|x₁ - x₂| + |u₁ - u₂|))
    (hℓx_lip : ∀ x₁ u₁ x₂ u₂, |ℓ_x x₁ u₁ - ℓ_x x₂ u₂| ≤ (L : ℝ) * (|x₁ - x₂| + |u₁ - u₂|))
    (hℓu_lip : ∀ x₁ u₁ x₂ u₂, |ℓ_u x₁ u₁ - ℓ_u x₂ u₂| ≤ (L : ℝ) * (|x₁ - x₂| + |u₁ - u₂|))
    (hgx_lip : ∀ x₁ x₂, |g_x x₁ - g_x x₂| ≤ (L : ℝ) * |x₁ - x₂|)
    (sys_opt : StrongControlledSystem P)
    (hopt : ∀ sys : StrongControlledSystem P,
      expectedHorizonCost wienerMeasure T P.runningCost P.terminalCost
          sys_opt.state sys_opt.control.process ≤
        expectedHorizonCost wienerMeasure T P.runningCost P.terminalCost
          sys.state sys.control.process)
    {p : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {q β : PredictableL2 wienerMeasure wienerFiltration T}
    {p₀ : C(ℝ≥0, ℝ) → ℝ}
    (hadj : IsStochasticAdjointSolution P b_x σ_x ℓ_x g_x sys_opt p q β p₀)
    (hp_pred : IsStronglyPredictable wienerFiltration p) :
    ∀ᵐ z ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration),
      ∀ v ∈ U_set,
        (b_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * p z.1 z.2 +
          σ_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * q z +
          ℓ_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) *
          (v - sys_opt.control.process z.1 z.2) ≥ 0 := by
  let μ_trim := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  rcases eq_or_ne T 0 with rfl | hT0
  · refine ae_iff.mpr (measure_mono_null (Set.subset_univ _) ?_)
    rw [MathFin.FilteredIto.CommonPredictable.trimMeasureT,
      trim_measurableSet_eq wienerFiltration.predictable_le_prod MeasurableSet.univ,
      MathFin.FilteredIto.CommonPredictable.timeMeasureT, Set.Ioc_self,
      Measure.restrict_empty, Measure.zero_prod]
    rfl
  have hX_opt_sm : StronglyMeasurable[wienerFiltration.predictable]
      (Function.uncurry sys_opt.state) :=
    sys_opt.isSolution.predictable.measurable.stronglyMeasurable
  have hu_opt_sm : StronglyMeasurable[wienerFiltration.predictable]
      (Function.uncurry sys_opt.control.process) :=
    sys_opt.control.predictable.measurable.stronglyMeasurable
  have hp_mem := hadj.memLp_trim hp_pred
  let hS : SmoothSMP P b_x b_u σ_x σ_u ℓ_x ℓ_u g_x M L :=
    ⟨hb_diff, hσ_diff, hℓ_diff, hg_diff, hbx_cont, hbu_cont, hσx_cont, hσu_cont,
      hℓx_cont, hℓu_cont, hgx_cont, hbx_bd, hbu_bd, hσx_bd, hσu_bd, hℓx_bd, hℓu_bd, hgx_bd,
      hbx_lip, hbu_lip, hσx_lip, hσu_lip, hℓx_lip, hℓu_lip, hgx_lip⟩
  have h_var_int : ∀ u : WienerAdmissibleControl T U_set,
      0 ≤ ∫ z : ℝ≥0 × C(ℝ≥0, ℝ),
        (b_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * p z.1 z.2 +
          σ_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * q z +
          ℓ_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) *
          (u.process z.1 z.2 - sys_opt.control.process z.1 z.2) ∂μ_trim :=
    fun u ↦ necessary_smp_variational_integral hU_conv hS sys_opt hopt hadj hp_pred hT0
      hX_opt_sm hu_opt_sm hp_mem u
  let F : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun z ↦
    b_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * p z.1 z.2 +
      σ_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * q z +
      ℓ_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)
  have hF_mem : MemLp F 2 μ_trim := by
    have h1 : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        b_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * p z.1 z.2) 2 μ_trim :=
      (hp_mem.abs.const_mul (M : ℝ)).mono'
        (((hbu_cont.measurable.comp (hX_opt_sm.measurable.prodMk hu_opt_sm.measurable)).mul
          hp_pred.measurable).stronglyMeasurable.aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hbu_bd _ _) (abs_nonneg _))
    have h2 : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        σ_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2) * q z) 2 μ_trim :=
      ((Lp.memLp q).abs.const_mul (M : ℝ)).mono'
        (((hσu_cont.measurable.comp (hX_opt_sm.measurable.prodMk hu_opt_sm.measurable)).mul
          (Lp.stronglyMeasurable q).measurable).stronglyMeasurable.aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hσu_bd _ _) (abs_nonneg _))
    have h3 : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
        ℓ_u (sys_opt.state z.1 z.2) (sys_opt.control.process z.1 z.2)) 2 μ_trim :=
      (memLp_const (M : ℝ)).mono'
        ((hℓu_cont.measurable.comp (hX_opt_sm.measurable.prodMk
          hu_opt_sm.measurable)).stronglyMeasurable.aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hℓu_bd _ _)
    exact (h1.add h2).add h3
  have h_ae_v : ∀ v ∈ U_set, (0 : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ) ≤ᵐ[μ_trim]
      fun z ↦ F z * (v - sys_opt.control.process z.1 z.2) := by
    intro v hv
    have hv_int : Integrable (fun z ↦ F z * (v - sys_opt.control.process z.1 z.2)) μ_trim :=
      hF_mem.integrable_mul ((memLp_const v).sub sys_opt.control.memLp)
    refine ae_nonneg_of_forall_setIntegral_nonneg hv_int fun A hA _ ↦ by
      classical
      let u_A_proc : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦
        if (t, ω) ∈ A then v else sys_opt.control.process t ω
      have huA_pred : IsStronglyPredictable wienerFiltration u_A_proc := by
        change StronglyMeasurable[wienerFiltration.predictable]
          (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
            if z ∈ A then v else Function.uncurry sys_opt.control.process z)
        exact StronglyMeasurable.ite hA stronglyMeasurable_const hu_opt_sm
      have huA_mem : MemLp (Function.uncurry u_A_proc) 2 μ_trim := by
        refine ((memLp_const |v|).add sys_opt.control.memLp.abs).mono'
          huA_pred.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs]
        dsimp only [Function.uncurry, u_A_proc, Pi.add_apply, Pi.abs_apply]
        split_ifs
        · linarith [abs_nonneg (sys_opt.control.process z.1 z.2)]
        · linarith [abs_nonneg v]
      have huA_U : ∀ t ω, u_A_proc t ω ∈ U_set := fun t ω ↦ by
        dsimp only [u_A_proc]
        split_ifs
        · exact hv
        · exact sys_opt.control.mem_constraint t ω
      have h_var := h_var_int ⟨u_A_proc, huA_pred, huA_mem, huA_U⟩
      have h_ind : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
            F z * (u_A_proc z.1 z.2 - sys_opt.control.process z.1 z.2)) =
          A.indicator (fun z ↦ F z * (v - sys_opt.control.process z.1 z.2)) := by
        ext z
        dsimp only [u_A_proc, Set.indicator]
        split_ifs <;> ring
      change 0 ≤ ∫ z, F z * (u_A_proc z.1 z.2 - sys_opt.control.process z.1 z.2) ∂μ_trim at h_var
      rwa [h_ind, integral_indicator hA] at h_var
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense U_set
  have h_ae_D : ∀ᵐ z ∂μ_trim, ∀ d ∈ D, 0 ≤ F z * (d.1 - sys_opt.control.process z.1 z.2) :=
    (ae_ball_iff hD_cnt).mpr fun d _ ↦ h_ae_v d.1 d.2
  filter_upwards [h_ae_D] with z hz v hv
  have h_cont_v : Continuous (fun y : U_set ↦ F z * (y.1 - sys_opt.control.process z.1 z.2)) :=
    continuous_const.mul ((continuous_subtype_val).sub continuous_const)
  have h_closed : IsClosed {y : U_set | 0 ≤ F z * (y.1 - sys_opt.control.process z.1 z.2)} :=
    isClosed_le continuous_const h_cont_v
  have hcl := h_closed.closure_subset_iff.mpr (fun y hy ↦ hz y hy)
  rw [hD_dense.closure_eq] at hcl
  exact hcl (Set.mem_univ (⟨v, hv⟩ : U_set))

end OptimizationDynamics.OptimalControl.Stochastic
