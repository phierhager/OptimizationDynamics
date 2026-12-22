/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.FilippovCesariAdvanced
import OptimizationDynamics.Foundations.Topology.ContinuousMap.Ascoli
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.OptimalControl.TonelliCesariHelpers

/-! # Unbounded Tonelli–Cesari Existence Theorem (`13.12`)

Proves `exists_unbounded_filippov_cesari_optimal_control` ([cesari1983]):
global existence of a constrained Bolza optimal control over a closed, possibly **unbounded**
control subset `U_set` of a finite-dimensional real normed space `V`, under:
- linear-in-control velocity growth `‖f t x u‖ ≤ C_f * (1 + ‖x‖ + ‖u‖)`,
- superlinear Tonelli–Nagumo coercivity `θ ‖u‖ ≤ L t x u` with `θ(r) / r → +∞` and `θ` bounded
  below on `[0, ∞)`,
- convexity of the velocity–cost epigraph `Q(t, x) = {(f t x u, r) | u ∈ U_set, L t x u ≤ r}`,
- closed state and terminal constraints `K_state`, `K_end`, and lower semicontinuous terminal cost
  `Φ` bounded below on `K_end`.

The proof shifts `L' = L + c₀ ≥ 0`, extracts a uniformly convergent state subsequence via
equi-integrability and Arzelà–Ascoli, applies diagonal weak-`L²` compactness to the truncated
triples `(1_{‖u_n‖ ≤ K} f_n, 1_{‖u_n‖ ≤ K} L'_n, 1_{‖u_n‖ ≤ K})`, passes to the limit as `K → ∞`
via tail `L¹` bounds and monotone convergence, enforces the epigraph inclusion a.e. using a
countable dense separating family and strict Hahn–Banach, and recovers a measurable control via
`exists_unbounded_filippov_measurable_selection`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology Metric
open scoped RealInnerProductSpace ENNReal

namespace OptimizationDynamics.OptimalControl

/-- **Unbounded Tonelli–Cesari Bolza optimal control existence under state and terminal
constraints** ([cesari1983]).
Over a closed (possibly unbounded) control subset `U_set` of a finite-dimensional real normed space
`V` and a finite-dimensional real inner product state space `E`, if `f` has linear-in-control
growth, `L` satisfies a superlinear Tonelli–Nagumo coercivity bound `θ ‖u‖ ≤ L t x u` with
`θ(r) / r → +∞`, the velocity–cost epigraph `Q(t, x)` is convex, `K_state, K_end` are closed, and
`Φ` is lower semicontinuous and bounded below on `K_end`, then every feasible problem attains its
global minimum among finite-cost constrained Bolza admissible pairs. -/
@[main_result, cite cesari1983
  "Chapter 9, Section 9.3, Unbounded Tonelli–Cesari existence with state constraints"]
theorem exists_unbounded_filippov_cesari_optimal_control
    {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (f : ℝ → E → V → E) (L : ℝ → E → V → ℝ) (Φ : E → ℝ)
    {a b : ℝ} (hab : a < b) (x₀ : E)
    {K_state K_end : Set E} (hK_state : IsClosed K_state) (hK_end : IsClosed K_end)
    {U_set : Set V} (hU_closed : IsClosed U_set)
    {C_f c₀ cΦ : ℝ} (hCf : 0 ≤ C_f) (hc₀ : 0 ≤ c₀)
    {θ : ℝ → ℝ}
    (hf_cont : Continuous (fun p : (ℝ × E) × V ↦ f p.1.1 p.1.2 p.2))
    (hL_cont : Continuous (fun p : (ℝ × E) × V ↦ L p.1.1 p.1.2 p.2))
    (hΦ_lsc : LowerSemicontinuous Φ)
    (hΦ_bdd : ∀ z ∈ K_end, -cΦ ≤ Φ z)
    (hf_growth : ∀ t ∈ Icc a b, ∀ x u, ‖f t x u‖ ≤ C_f * (1 + ‖x‖ + ‖u‖))
    (hL_coerc : ∀ t ∈ Icc a b, ∀ x u, θ ‖u‖ ≤ L t x u)
    (hθ_bdd : ∀ r ≥ 0, -c₀ ≤ θ r)
    (hθ_superlin : Tendsto (fun r : ℝ ↦ θ r / r) atTop atTop)
    (hQ_conv : ∀ t ∈ Icc a b, ∀ x : E,
      Convex ℝ {q : E × ℝ | ∃ u ∈ U_set, q.1 = f t x u ∧ L t x u ≤ q.2})
    (hfeas : ∃ (x : ℝ → E) (u : ℝ → V),
      IsConstrainedBolzaAdmissible f a b x₀ K_state K_end U_set x u ∧
      IntegrableOn (fun t ↦ L t (x t) (u t)) (Icc a b)) :
    ∃ (x_opt : ℝ → E) (u_opt : ℝ → V),
      IsConstrainedBolzaAdmissible f a b x₀ K_state K_end U_set x_opt u_opt ∧
      IntegrableOn (fun t ↦ L t (x_opt t) (u_opt t)) (Icc a b) ∧
      ∀ (x : ℝ → E) (u : ℝ → V),
        IsConstrainedBolzaAdmissible f a b x₀ K_state K_end U_set x u →
        IntegrableOn (fun t ↦ L t (x t) (u t)) (Icc a b) →
          bolzaCost L Φ a b x_opt u_opt ≤ bolzaCost L Φ a b x u := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp)
  have hba : 0 < b - a := sub_pos.mpr hab
  -- Shifted nonnegative running cost `L' = L + c₀ ≥ 0` and growth function `θ' = θ + c₀ ≥ 0`.
  let L' : ℝ → E → V → ℝ := fun t x u ↦ L t x u + c₀
  let θ' : ℝ → ℝ := fun r ↦ θ r + c₀
  have hL'_cont : Continuous (fun p : (ℝ × E) × V ↦ L' p.1.1 p.1.2 p.2) :=
    hL_cont.add continuous_const
  have hL'_ge_θ' : ∀ t ∈ Icc a b, ∀ x u, θ' ‖u‖ ≤ L' t x u := fun t ht x u ↦
    add_le_add_left (hL_coerc t ht x u) c₀
  have hθ'_nn : ∀ r ≥ 0, 0 ≤ θ' r := fun r hr ↦ by linarith [hθ_bdd r hr]
  have hL'_nn : ∀ t ∈ Icc a b, ∀ x u, 0 ≤ L' t x u := fun t ht x u ↦
    (hθ'_nn ‖u‖ (norm_nonneg u)).trans (hL'_ge_θ' t ht x u)
  -- Superlinear property: for any `M`, there exists `R_M ≥ 1` with `M * r ≤ θ' r` for `r ≥ R_M`.
  have h_sup : ∀ M : ℝ, ∃ R_M ≥ (1 : ℝ), ∀ r ≥ R_M, M * r ≤ θ' r := fun M ↦ by
    have hev := hθ_superlin.eventually (Ici_mem_atTop M)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨R₀, hR₀⟩ := hev
    refine ⟨max R₀ 1, le_max_right _ _, fun r hr ↦ ?_⟩
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans hr)
    have h1 : M ≤ θ r / r := hR₀ r ((le_max_left R₀ 1).trans hr)
    have h2 : M * r ≤ θ r := (le_div_iff₀ hr_pos).mp h1
    dsimp only [θ']; linarith
  -- Lower bound on the admissible cost set `S`.
  let Adm : (ℝ → E) → (ℝ → V) → Prop := fun x u ↦
    IsConstrainedBolzaAdmissible f a b x₀ K_state K_end U_set x u ∧
      IntegrableOn (fun t ↦ L t (x t) (u t)) (Icc a b)
  let S : Set ℝ := {c : ℝ | ∃ x u, Adm x u ∧ c = bolzaCost L Φ a b x u}
  have h_cost_rel : ∀ x u, Adm x u →
      bolzaCost L Φ a b x u = Φ (x b) + (∫ t in Icc a b, L' t (x t) (u t)) - c₀ * (b - a) := by
    intro x u ⟨_, hLi⟩
    have h1 : ∫ t in a..b, L t (x t) (u t) = ∫ t in Icc a b, L t (x t) (u t) := by
      rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Icc_eq_integral_Ioc]
    have h2 : ∫ t in Icc a b, L' t (x t) (u t) =
        (∫ t in Icc a b, L t (x t) (u t)) + c₀ * (b - a) := by
      dsimp only [L']
      rw [integral_add hLi (integrableOn_const (hs := measure_Icc_lt_top.ne)),
        setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab.le]
      ring
    simp only [bolzaCost, h1]; linarith
  have hS_bdd : BddBelow S := by
    refine ⟨-cΦ - c₀ * (b - a), ?_⟩
    rintro c ⟨x, u, hadm, rfl⟩
    rw [h_cost_rel x u hadm]
    have h1 : -cΦ ≤ Φ (x b) := hΦ_bdd (x b) hadm.1.2.2.2.2.2.1
    have h2 : 0 ≤ ∫ t in Icc a b, L' t (x t) (u t) :=
      setIntegral_nonneg measurableSet_Icc fun t ht ↦ hL'_nn t ht _ _
    linarith
  obtain ⟨xf, uf, hfeas_adm⟩ := hfeas
  have hS_ne : S.Nonempty := ⟨bolzaCost L Φ a b xf uf, xf, uf, hfeas_adm, rfl⟩
  let J_star : ℝ := sInf S
  -- Extract minimizing sequence `(xn, un)` with `bolzaCost ≤ J_star + 1 / (n + 1)`.
  have h_min_seq : ∀ n : ℕ, ∃ (x : ℝ → E) (u : ℝ → V),
      Adm x u ∧ bolzaCost L Φ a b x u ≤ J_star + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : J_star < J_star + 1 / ((n : ℝ) + 1) :=
      lt_add_of_pos_right J_star (by positivity)
    obtain ⟨c, ⟨x, u, hadm, rfl⟩, hc⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨x, u, hadm, hc.le⟩
  choose xn un h_adm h_cost_le using h_min_seq
  -- Uniform `L¹` bound on `L'_n`, `‖u_n‖`, and uniform `L∞` bound on `x_n`.
  let B : ℝ := max (J_star + 1 + cΦ + c₀ * (b - a)) 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hL'_int : ∀ n, IntegrableOn (fun t ↦ L' t (xn n t) (un n t)) (Icc a b) := fun n ↦
    (h_adm n).2.add (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hL'_int_le : ∀ n, ∫ t in Icc a b, L' t (xn n t) (un n t) ≤ B := fun n ↦ by
    have h1 := h_cost_le n
    rw [h_cost_rel (xn n) (un n) (h_adm n)] at h1
    have h2 : -cΦ ≤ Φ (xn n b) := hΦ_bdd (xn n b) (h_adm n).1.2.2.2.2.2.1
    have h3 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (by linarith : ∫ t in Icc a b, L' t (xn n t) (un n t) ≤
      J_star + 1 + cΦ + c₀ * (b - a)).trans (le_max_left _ _)
  -- Measurability helper for compositions with `(t, xn n t, un n t)`.
  have hxn_cont : ∀ n, ContinuousOn (xn n) (Icc a b) := fun n ↦ by
    simpa only [uIcc_of_le hab.le] using (h_adm n).1.2.2.2.1.continuousOn
  have h_f_am : ∀ n, AEStronglyMeasurable (fun t ↦ f t (xn n t) (un n t)) μ := fun n ↦
    (hf_cont.measurable.comp_aemeasurable
      ((aemeasurable_id.prodMk
        ((hxn_cont n).aestronglyMeasurable measurableSet_Icc).aemeasurable).prodMk
        (h_adm n).1.1.aemeasurable)).aestronglyMeasurable
  have h_L'_am : ∀ n, AEStronglyMeasurable (fun t ↦ L' t (xn n t) (un n t)) μ := fun n ↦
    (hL'_cont.measurable.comp_aemeasurable
      ((aemeasurable_id.prodMk
        ((hxn_cont n).aestronglyMeasurable measurableSet_Icc).aemeasurable).prodMk
        (h_adm n).1.1.aemeasurable)).aestronglyMeasurable
  -- Uniform `L¹` bound on `‖u_n‖` and tail equi-integrability from superlinear `θ'`.
  have hu_int : ∀ n, IntegrableOn (fun t ↦ ‖un n t‖) (Icc a b) := fun n ↦ by
    obtain ⟨R₁, hR₁_ge, hR₁⟩ := h_sup 1
    refine ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := R₁)).add
      (hL'_int n)).mono' (h_adm n).1.1.aestronglyMeasurable.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hnn := hL'_nn t ht (xn n t) (un n t)
    by_cases hle : ‖un n t‖ ≤ R₁
    · exact hle.trans (le_add_of_nonneg_right hnn)
    · have h1 := hR₁ ‖un n t‖ (le_of_not_ge hle)
      have h2 := hL'_ge_θ' t ht (xn n t) (un n t)
      have h3 : ‖un n t‖ ≤ L' t (xn n t) (un n t) := by linarith
      exact h3.trans (le_add_of_nonneg_left (by linarith [hR₁_ge]))
  have h_tail_u : ∀ (M : ℝ), 0 < M → ∃ R_M ≥ (1 : ℝ), ∀ n (A : Set ℝ), MeasurableSet A →
      ∫ t in A, ‖un n t‖ ∂μ ≤ R_M * (μ A).toReal + B / M := by
    intro M hM
    obtain ⟨R_M, hRM_ge, hRM⟩ := h_sup M
    refine ⟨R_M, hRM_ge, fun n A hA ↦ ?_⟩
    have h_pt : ∀ t ∈ Icc a b, ‖un n t‖ ≤ R_M + L' t (xn n t) (un n t) / M := fun t ht ↦ by
      by_cases hle : ‖un n t‖ ≤ R_M
      · have : 0 ≤ L' t (xn n t) (un n t) / M := div_nonneg (hL'_nn t ht _ _) hM.le
        linarith
      · have h1 : M * ‖un n t‖ ≤ L' t (xn n t) (un n t) :=
          (hRM ‖un n t‖ (le_of_not_ge hle)).trans (hL'_ge_θ' t ht _ _)
        have h2 : ‖un n t‖ ≤ L' t (xn n t) (un n t) / M := by
          rw [le_div_iff₀ hM]; linarith
        linarith [show 0 ≤ R_M by linarith]
    calc ∫ t in A, ‖un n t‖ ∂μ
        ≤ ∫ t in A, (R_M + L' t (xn n t) (un n t) / M) ∂μ := by
          have h_uA : Integrable (fun t ↦ ‖un n t‖) (μ.restrict A) :=
            Integrable.mono_measure (hu_int n) Measure.restrict_le_self
          have h_rA : Integrable (fun t ↦ R_M + L' t (xn n t) (un n t) / M) (μ.restrict A) :=
            (integrableOn_const (C := R_M) (hs := measure_ne_top μ A)).add
              (Integrable.mono_measure ((hL'_int n).div_const M) Measure.restrict_le_self)
          refine integral_mono_ae h_uA h_rA ?_
          filter_upwards [Measure.restrict_le_self.absolutelyContinuous
            (ae_restrict_mem measurableSet_Icc)] with t ht
          exact h_pt t ht
      _ = R_M * (μ A).toReal + (∫ t in A, L' t (xn n t) (un n t) ∂μ) / M := by
          rw [integral_add (integrableOn_const (C := R_M) (hs := measure_ne_top μ A))
            (Integrable.mono_measure ((hL'_int n).div_const M) Measure.restrict_le_self),
            setIntegral_const, smul_eq_mul, mul_comm, Measure.real, integral_div]
      _ ≤ R_M * (μ A).toReal + B / M := by
          gcongr
          calc ∫ t in A, L' t (xn n t) (un n t) ∂μ
              ≤ ∫ t, L' t (xn n t) (un n t) ∂μ :=
                setIntegral_le_integral (hL'_int n) (by
                  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
                  exact hL'_nn t ht _ _)
            _ ≤ B := hL'_int_le n
  obtain ⟨R₁, hR₁_ge, hR₁_bd⟩ := h_tail_u 1 zero_lt_one
  let B₁ : ℝ := R₁ * (b - a) + B
  have hB₁_nn : 0 ≤ B₁ := by positivity
  have hu_int_le : ∀ n, ∫ t in Icc a b, ‖un n t‖ ≤ B₁ := fun n ↦ by
    have h := hR₁_bd n (Icc a b) measurableSet_Icc
    rw [Measure.restrict_restrict measurableSet_Icc, inter_self] at h
    simpa [μ, Measure.restrict_apply measurableSet_Icc, Real.volume_real_Icc_of_le hab.le,
      ENNReal.toReal_ofReal hba.le, B₁, Measure.real] using h
  -- Uniform `L∞` bound on `xn n` via `L¹` Grönwall.
  let R_x : ℝ := (‖x₀‖ + C_f * (b - a) + C_f * B₁) * Real.exp (C_f * (b - a))
  have hRx_nn : 0 ≤ R_x := by positivity
  have hvn_int : ∀ n, IntegrableOn (fun t ↦ f t (xn n t) (un n t)) (Icc a b) := fun n ↦ by
    obtain ⟨Mn, hMn⟩ := (isCompact_Icc.image_of_continuousOn (hxn_cont n).norm).bddAbove
    refine (((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := 1 + max Mn 0)).add
      (hu_int n)).const_mul C_f).mono' (h_f_am n) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hf_growth t ht _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left
        (add_le_add_right ((hMn ⟨t, ht, rfl⟩).trans (le_max_left _ _)) 1) _) hCf)
  have hxn_bd : ∀ n, ∀ t ∈ Icc a b, ‖xn n t‖ ≤ R_x := fun n ↦ by
    have hx_ie := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab.le (hvn_int n)).mp ⟨(h_adm n).1.2.2.2.1, (h_adm n).1.2.2.2.2.2.2⟩
    have hle : ∀ t ∈ Icc a b, ‖xn n t‖ ≤
        (‖x₀‖ + C_f * (b - a) + C_f * B₁) + ∫ s in a..t, C_f * ‖xn n s‖ := fun t ht ↦ by
      rw [hx_ie t ht, (h_adm n).1.2.2.1]
      have h_rhs_i : IntervalIntegrable (fun s ↦ C_f * (1 + ‖xn n s‖ + ‖un n s‖)) volume a t := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
        exact (((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := 1)).add
          ((hxn_cont n).norm.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc).add
          ((hu_int n).mono_set (Icc_subset_Icc_right ht.2))).const_mul C_f
      have h_f_i : IntervalIntegrable (fun s ↦ ‖f s (xn n s) (un n s)‖) volume a t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hvn_int n).mono_set (Icc_subset_Icc_right ht.2)).norm
      calc ‖x₀ + ∫ s in a..t, f s (xn n s) (un n s)‖
          ≤ ‖x₀‖ + ‖∫ s in a..t, f s (xn n s) (un n s)‖ := norm_add_le _ _
        _ ≤ ‖x₀‖ + ∫ s in a..t, ‖f s (xn n s) (un n s)‖ :=
            add_le_add_right (intervalIntegral.norm_integral_le_integral_norm ht.1) _
        _ ≤ ‖x₀‖ + ∫ s in a..t, C_f * (1 + ‖xn n s‖ + ‖un n s‖) :=
            add_le_add_right (intervalIntegral.integral_mono_ae_restrict ht.1 h_f_i h_rhs_i
              (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
                  exact hf_growth s ⟨hs.1, hs.2.trans ht.2⟩ _ _)) _
        _ = ‖x₀‖ + (C_f * (t - a) + C_f * (∫ s in a..t, ‖un n s‖) +
              ∫ s in a..t, C_f * ‖xn n s‖) := by
            congr 1
            have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume a t :=
              intervalIntegrable_const
            have hix : IntervalIntegrable (fun s ↦ ‖xn n s‖) volume a t :=
              ((hxn_cont n).norm.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
            have hiu : IntervalIntegrable (fun s ↦ ‖un n s‖) volume a t :=
              (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
                ((hu_int n).mono_set (Icc_subset_Icc_right ht.2))
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_add (hi1.add hix) hiu,
              intervalIntegral.integral_add hi1 hix,
              intervalIntegral.integral_const, smul_eq_mul, mul_one,
              intervalIntegral.integral_const_mul]
            ring
        _ ≤ (‖x₀‖ + C_f * (b - a) + C_f * B₁) + ∫ s in a..t, C_f * ‖xn n s‖ := by
            have h1 : ∫ s in a..t, ‖un n s‖ ≤ B₁ := by
              rw [intervalIntegral.integral_of_le ht.1]
              exact (setIntegral_mono_set (hu_int n) (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (Eventually.of_forall fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩)).trans (hu_int_le n)
            nlinarith [ht.2]
    intro t ht
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 (hxn_cont n).norm
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ ↦ hCf)
      hle t ht
    exact hgr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      rw [intervalIntegral.integral_const, smul_eq_mul]; nlinarith [ht.2])) (by positivity))
  -- Equicontinuity of `xn` from superlinear tail bound + Arzelà–Ascoli.
  have hxn_diff : ∀ n, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ∀ (M : ℝ), 0 < M → ∀ R_M ≥ (1 : ℝ),
      (∀ m (A : Set ℝ), MeasurableSet A →
        ∫ τ in A, ‖un m τ‖ ∂μ ≤ R_M * (μ A).toReal + B / M) →
      ‖xn n t - xn n s‖ ≤ C_f * (1 + R_x + R_M) * (t - s) + C_f * B / M := by
    intro n s hs t ht hst M hM R_M hRM_ge htail
    have hx_ie := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab.le (hvn_int n)).mp ⟨(h_adm n).1.2.2.2.1, (h_adm n).1.2.2.2.2.2.2⟩
    have h_eq : xn n t - xn n s = ∫ τ in s..t, f τ (xn n τ) (un n τ) := by
      rw [hx_ie t ht, hx_ie s hs, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            ((hvn_int n).mono_set (Icc_subset_Icc_right ht.2)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
            ((hvn_int n).mono_set (Icc_subset_Icc_right hs.2)))]
    rw [h_eq]
    have h_rhs_i : IntegrableOn (fun τ ↦ C_f * (1 + R_x + ‖un n τ‖)) (Ioc s t) :=
      ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 1 + R_x)).add
        ((hu_int n).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)))).const_mul C_f
    calc ‖∫ τ in s..t, f τ (xn n τ) (un n τ)‖
        ≤ ∫ τ in s..t, ‖f τ (xn n τ) (un n τ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hst
      _ = ∫ τ in Ioc s t, ‖f τ (xn n τ) (un n τ)‖ := intervalIntegral.integral_of_le hst
      _ ≤ ∫ τ in Ioc s t, C_f * (1 + R_x + ‖un n τ‖) := by
          refine integral_mono_ae ((hvn_int n).mono_set
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2))).norm h_rhs_i ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
          have hτ_ab : τ ∈ Icc a b := ⟨hs.1.trans hτ.1.le, hτ.2.trans ht.2⟩
          exact (hf_growth τ hτ_ab _ _).trans
            (mul_le_mul_of_nonneg_left (add_le_add_left
              (add_le_add_right (hxn_bd n τ hτ_ab) 1) _) hCf)
      _ = C_f * ((1 + R_x) * (t - s) + ∫ τ in Ioc s t, ‖un n τ‖ ∂μ) := by
          have h_res : μ.restrict (Ioc s t) = volume.restrict (Ioc s t) :=
            Measure.restrict_restrict_of_subset
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2))
          have h_cI : IntegrableOn (fun _ : ℝ ↦ 1 + R_x) (Ioc s t) :=
            integrableOn_const (C := 1 + R_x) (hs := measure_Ioc_lt_top.ne)
          have h_uI : IntegrableOn (fun τ ↦ ‖un n τ‖) (Ioc s t) :=
            (hu_int n).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2))
          rw [integral_const_mul, integral_add h_cI h_uI,
            setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hst, h_res]
          ring
      _ ≤ C_f * ((1 + R_x) * (t - s) + (R_M * (t - s) + B / M)) := by
          have h1 := htail n (Ioc s t) measurableSet_Ioc
          have hμ_eq : (μ (Ioc s t)).toReal = t - s := by
            rw [Measure.restrict_apply measurableSet_Ioc,
              inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)),
              ← Measure.real, Real.volume_real_Ioc_of_le hst]
          rw [hμ_eq] at h1
          exact mul_le_mul_of_nonneg_left (add_le_add_right h1 _) hCf
      _ = C_f * (1 + R_x + R_M) * (t - s) + C_f * B / M := by ring
  let curves : ℕ → C(Icc a b, E) := fun n ↦
    ⟨fun t ↦ xn n t.1, continuousOn_iff_continuous_domRestrict.mp (hxn_cont n)⟩
  have h_equi : Equicontinuous (fun n ↦ (curves n : Icc a b → E)) := by
    intro t
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    let M : ℝ := 2 * (C_f * B + 1) / ε
    have hM_pos : 0 < M := by positivity
    obtain ⟨R_M, hRM_ge, htail⟩ := h_tail_u M hM_pos
    let δ : ℝ := ε / (2 * (C_f * (1 + R_x + R_M) + 1))
    refine ⟨δ, by positivity, fun s hs n ↦ ?_⟩
    have hst_d : |s.1 - t.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hs
    have h_bd : ‖xn n s.1 - xn n t.1‖ ≤ C_f * (1 + R_x + R_M) * |s.1 - t.1| + C_f * B / M := by
      rcases le_or_gt t.1 s.1 with hle | hlt
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hxn_diff n t.1 t.2 s.1 s.2 hle M hM_pos R_M hRM_ge htail
      · rw [norm_sub_rev, abs_of_neg (sub_neg.mpr hlt), neg_sub]
        exact hxn_diff n s.1 s.2 t.1 t.2 hlt.le M hM_pos R_M hRM_ge htail
    have h1 : C_f * (1 + R_x + R_M) * |s.1 - t.1| < ε / 2 := by
      have hden : 0 < 2 * (C_f * (1 + R_x + R_M) + 1) := by positivity
      calc C_f * (1 + R_x + R_M) * |s.1 - t.1|
          ≤ C_f * (1 + R_x + R_M) * δ := mul_le_mul_of_nonneg_left hst_d.le (by positivity)
        _ < (C_f * (1 + R_x + R_M) + 1) * δ :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε / 2 := by dsimp only [δ]; field_simp
    have h2 : C_f * B / M < ε / 2 := by
      have hden : 0 < C_f * B + 1 := by positivity
      have heq : C_f * B / M = ε / 2 * (C_f * B / (C_f * B + 1)) := by dsimp only [M]; field_simp
      rw [heq]
      calc ε / 2 * (C_f * B / (C_f * B + 1))
          < ε / 2 * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).mpr (by linarith)) (half_pos hε)
        _ = ε / 2 := mul_one _
    rw [dist_eq_norm, norm_sub_rev]; exact lt_of_le_of_lt h_bd (by linarith)
  have h_mem_cb : ∀ n (t : Icc a b), curves n t ∈ closedBall (0 : E) R_x := fun n t ↦ by
    rw [mem_closedBall, dist_zero_right]; exact hxn_bd n t.1 t.2
  obtain ⟨xC, _, φ₁, hφ₁, hx_unif⟩ :=
    (ContinuousMap.isCompact_closure_range_of_equicontinuous
      (isCompact_closedBall (0 : E) R_x) h_equi h_mem_cb).tendsto_subseq
      (fun n ↦ subset_closure ⟨n, rfl⟩)
  let x_star : ℝ → E := fun t ↦ xC (projIcc a b hab.le t)
  have hx_star_cont : Continuous x_star := xC.continuous.comp continuous_projIcc
  have hx_star_unif : ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ t ∈ Icc a b, ‖xn (φ₁ j) t - x_star t‖ ≤ ε := by
    intro ε hε
    have hu := Metric.tendstoUniformly_iff.mp
      (ContinuousMap.tendsto_iff_tendstoUniformly.mp hx_unif) ε hε
    rw [Filter.eventually_atTop] at hu
    obtain ⟨N, hN⟩ := hu
    refine ⟨N, fun j hj t ht ↦ ?_⟩
    have := hN j hj ⟨t, ht⟩
    rw [dist_eq_norm, norm_sub_rev] at this
    dsimp only [x_star]; rw [projIcc_of_mem hab.le ht]; exact le_of_lt this
  have hx_star_bd : ∀ t ∈ Icc a b, ‖x_star t‖ ≤ R_x := fun t ht ↦
    le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hx_star_unif ε hε
      calc ‖x_star t‖ ≤ ‖x_star t - xn (φ₁ N) t‖ + ‖xn (φ₁ N) t‖ := by
            simpa [sub_add_cancel] using norm_add_le (x_star t - xn (φ₁ N) t) (xn (φ₁ N) t)
        _ ≤ ε + R_x := add_le_add (by rw [norm_sub_rev]; exact hN N le_rfl t ht) (hxn_bd _ t ht)
        _ = R_x + ε := add_comm _ _
  have hx_star_a : x_star a = x₀ := by
    have hlim : Tendsto (fun j ↦ xn (φ₁ j) a) atTop (𝓝 (x_star a)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := hx_star_unif (ε / 2) (half_pos hε)
      refine ⟨N, fun j hj ↦ lt_of_le_of_lt
        (by rw [dist_eq_norm]; exact hN j hj a (left_mem_Icc.mpr hab.le)) (half_lt_self hε)⟩
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun j ↦ ((h_adm (φ₁ j)).1.2.2.1).symm)
  have hx_star_K : ∀ t ∈ Icc a b, x_star t ∈ K_state := fun t ht ↦ by
    have hlim : Tendsto (fun j ↦ xn (φ₁ j) t) atTop (𝓝 (x_star t)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := hx_star_unif (ε / 2) (half_pos hε)
      refine ⟨N, fun j hj ↦ lt_of_le_of_lt
        (by rw [dist_eq_norm]; exact hN j hj t ht) (half_lt_self hε)⟩
    exact hK_state.mem_of_tendsto hlim
      (Eventually.of_forall fun j ↦ (h_adm (φ₁ j)).1.2.2.2.2.1 t ht)
  have hx_star_end : x_star b ∈ K_end := by
    have hlim : Tendsto (fun j ↦ xn (φ₁ j) b) atTop (𝓝 (x_star b)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := hx_star_unif (ε / 2) (half_pos hε)
      refine ⟨N, fun j hj ↦ lt_of_le_of_lt
        (by rw [dist_eq_norm]; exact hN j hj b (right_mem_Icc.mpr hab.le)) (half_lt_self hε)⟩
    exact hK_end.mem_of_tendsto hlim
      (Eventually.of_forall fun j ↦ (h_adm (φ₁ j)).1.2.2.2.2.2.1)
  -- Truncated triples `(1_{S_{K,j}} v_j, 1_{S_{K,j}} L'_j, 1_{S_{K,j}})` and diagonal weak `L²`.
  let S_trunc : ℕ → ℕ → Set ℝ := fun K n ↦ {t : ℝ | ‖un n t‖ ≤ (K : ℝ)}
  have hS_meas : ∀ K n, MeasurableSet (S_trunc K n) := fun K n ↦
    measurableSet_le (h_adm n).1.1.norm measurable_const
  let vT : ℕ → ℕ → ℝ → E := fun K n ↦ (S_trunc K n).indicator (fun t ↦ f t (xn n t) (un n t))
  let lT : ℕ → ℕ → ℝ → ℝ := fun K n ↦ (S_trunc K n).indicator (fun t ↦ L' t (xn n t) (un n t))
  let aT : ℕ → ℕ → ℝ → ℝ := fun K n ↦ (S_trunc K n).indicator (fun _ ↦ (1 : ℝ))
  have hBL_ex : ∀ K : ℕ, ∃ B_K ≥ (0 : ℝ), ∀ t ∈ Icc a b, ∀ x ∈ closedBall (0 : E) R_x,
      ∀ u ∈ closedBall (0 : V) (K : ℝ), L' t x u ≤ B_K := fun K ↦ by
    have hK_cpt : IsCompact ((Icc a b ×ˢ closedBall (0 : E) R_x) ×ˢ closedBall (0 : V) (K : ℝ)) :=
      (isCompact_Icc.prod (isCompact_closedBall 0 R_x)).prod (isCompact_closedBall 0 K)
    obtain ⟨M, hM⟩ := (hK_cpt.image_of_continuousOn hL'_cont.continuousOn).bddAbove
    exact ⟨max M 0, le_max_right _ _, fun t ht x hx u hu ↦
      (hM ⟨((t, x), u), ⟨⟨ht, hx⟩, hu⟩, rfl⟩).trans (le_max_left _ _)⟩
  choose B_L hBL_nn hBL using hBL_ex
  have hvT_meas : ∀ K n, AEStronglyMeasurable (vT K (φ₁ n)) μ := fun K n ↦
    (h_f_am (φ₁ n)).indicator (hS_meas K (φ₁ n))
  have hvT_bd : ∀ K n, ∀ᵐ t ∂μ, ‖vT K (φ₁ n) t‖ ≤ C_f * (1 + R_x + K) := fun K n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    by_cases h : t ∈ S_trunc K (φ₁ n)
    · simp only [vT, indicator_of_mem h]
      exact (hf_growth t ht _ _).trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add le_rfl (hxn_bd _ t ht)) h) hCf)
    · simp only [vT, indicator_of_notMem h, norm_zero]; positivity
  obtain ⟨φ₂, wK, hφ₂, hwK_int, hwK_bd, hwK_lim⟩ :=
    weakL2_diag_subseq (v := fun K n ↦ vT K (φ₁ n)) (B := fun K ↦ C_f * (1 + R_x + K))
      hvT_meas hvT_bd
  have hlT_meas : ∀ K n, AEStronglyMeasurable (lT K (φ₁ (φ₂ n))) μ := fun K n ↦
    (h_L'_am (φ₁ (φ₂ n))).indicator (hS_meas K (φ₁ (φ₂ n)))
  have hlT_bd : ∀ K n, ∀ᵐ t ∂μ, ‖lT K (φ₁ (φ₂ n)) t‖ ≤ B_L K := fun K n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    by_cases h : t ∈ S_trunc K (φ₁ (φ₂ n))
    · simp only [lT, indicator_of_mem h, Real.norm_of_nonneg (hL'_nn t ht _ _)]
      exact hBL K t ht _ (by simpa [mem_closedBall, dist_zero_right] using hxn_bd _ t ht)
        _ (by rw [mem_closedBall, dist_zero_right]; exact h)
    · simp only [lT, indicator_of_notMem h, norm_zero]; exact hBL_nn K
  obtain ⟨φ₃, lK, hφ₃, hlK_int, hlK_bd, hlK_lim⟩ :=
    weakL2_diag_subseq (v := fun K n ↦ lT K (φ₁ (φ₂ n))) (B := B_L) hlT_meas hlT_bd
  have haT_meas : ∀ K n, AEStronglyMeasurable (aT K (φ₁ (φ₂ (φ₃ n)))) μ := fun K n ↦
    aestronglyMeasurable_const.indicator (hS_meas K (φ₁ (φ₂ (φ₃ n))))
  have haT_bd : ∀ K n, ∀ᵐ t ∂μ, ‖aT K (φ₁ (φ₂ (φ₃ n))) t‖ ≤ (1 : ℝ) := fun K n ↦
    Eventually.of_forall fun t ↦ by
      dsimp only [aT]; by_cases h : t ∈ S_trunc K (φ₁ (φ₂ (φ₃ n))) <;> simp [h]
  obtain ⟨φ₄, aK, hφ₄, haK_int, haK_bd, haK_lim⟩ :=
    weakL2_diag_subseq (v := fun K n ↦ aT K (φ₁ (φ₂ (φ₃ n)))) (B := fun _ ↦ (1 : ℝ))
      haT_meas haT_bd
  let φ : ℕ → ℕ := fun j ↦ φ₁ (φ₂ (φ₃ (φ₄ j)))
  have hφ_ge : ∀ j, j ≤ φ j := fun j ↦
    (hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄))).id_le j
  have hw_weak : ∀ K (g : ℝ → E), AEStronglyMeasurable g μ →
      (∃ C : ℝ, ∀ᵐ t ∂μ, ‖g t‖ ≤ C) →
      Tendsto (fun j ↦ ∫ t in Icc a b, ⟪g t, vT K (φ j) t⟫) atTop
        (𝓝 (∫ t in Icc a b, ⟪g t, wK K t⟫)) := fun K g hg hb ↦
    (hwK_lim K g hg hb).comp (hφ₃.comp hφ₄).tendsto_atTop
  have hl_weak : ∀ K (g : ℝ → ℝ), AEStronglyMeasurable g μ →
      (∃ C : ℝ, ∀ᵐ t ∂μ, ‖g t‖ ≤ C) →
      Tendsto (fun j ↦ ∫ t in Icc a b, g t * lT K (φ j) t) atTop
        (𝓝 (∫ t in Icc a b, g t * lK K t)) := fun K g hg hb ↦ by
    have h := (hlK_lim K g hg hb).comp hφ₄.tendsto_atTop
    simpa only [Function.comp_def, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      mul_comm] using h
  have ha_weak : ∀ K (g : ℝ → ℝ), AEStronglyMeasurable g μ →
      (∃ C : ℝ, ∀ᵐ t ∂μ, ‖g t‖ ≤ C) →
      Tendsto (fun j ↦ ∫ t in Icc a b, g t * aT K (φ j) t) atTop
        (𝓝 (∫ t in Icc a b, g t * aK K t)) := fun K g hg hb ↦ by
    simpa only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_comm] using
      haK_lim K g hg hb
  -- Tail `L¹` bound for `vT K n` vs `f_n`, uniform in `n`.
  have h_tail_v : ∀ (ε : ℝ), 0 < ε → ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ n,
      ∫ t in (S_trunc K n)ᶜ, ‖f t (xn n t) (un n t)‖ ∂μ ≤ ε := by
    intro ε hε
    let M : ℝ := 2 * (C_f * B + 1) / ε
    have hM_pos : 0 < M := by positivity
    obtain ⟨R_M, hRM_ge, htail⟩ := h_tail_u M hM_pos
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * (C_f * (1 + R_x + R_M) * B₁ + 1) / ε)
    refine ⟨max K₀ 1, fun K hK n ↦ ?_⟩
    have hK_pos : (0 : ℝ) < K := by
      have : 1 ≤ K := (le_max_right K₀ 1).trans hK
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one this)
    have hmeas_c : (μ (S_trunc K n)ᶜ).toReal ≤ B₁ / (K : ℝ) := by
      have hu_sub : Integrable (fun t ↦ ‖un n t‖) (μ.restrict (S_trunc K n)ᶜ) :=
        Integrable.mono_measure (hu_int n) Measure.restrict_le_self
      have h1 : (K : ℝ) * (μ (S_trunc K n)ᶜ).toReal ≤ ∫ t in (S_trunc K n)ᶜ, ‖un n t‖ ∂μ := by
        calc (K : ℝ) * (μ (S_trunc K n)ᶜ).toReal
            = ∫ _t in (S_trunc K n)ᶜ, (K : ℝ) ∂μ := by
                rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
          _ ≤ ∫ t in (S_trunc K n)ᶜ, ‖un n t‖ ∂μ :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _)) hu_sub
                (hS_meas K n).compl fun t ht ↦ le_of_lt (lt_of_not_ge ht)
      have h2 : ∫ t in (S_trunc K n)ᶜ, ‖un n t‖ ∂μ ≤ B₁ :=
        (setIntegral_le_integral (hu_int n) (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans
          (hu_int_le n)
      exact (le_div_iff₀ hK_pos).mpr (by linarith)
    calc ∫ t in (S_trunc K n)ᶜ, ‖f t (xn n t) (un n t)‖ ∂μ
        ≤ ∫ t in (S_trunc K n)ᶜ, C_f * (1 + R_x + ‖un n t‖) ∂μ := by
          have h_c_sub : Integrable (fun _ : ℝ ↦ 1 + R_x) (μ.restrict (S_trunc K n)ᶜ) :=
            integrableOn_const (hs := measure_ne_top μ _)
          have h_u_sub : Integrable (fun t ↦ ‖un n t‖) (μ.restrict (S_trunc K n)ᶜ) :=
            Integrable.mono_measure (hu_int n) Measure.restrict_le_self
          have h_rhs_sub : Integrable (fun t ↦ C_f * (1 + R_x + ‖un n t‖))
              (μ.restrict (S_trunc K n)ᶜ) := (h_c_sub.add h_u_sub).const_mul C_f
          refine integral_mono_ae
            (Integrable.mono_measure (hvn_int n).norm Measure.restrict_le_self) h_rhs_sub ?_
          filter_upwards [ae_restrict_of_ae (ae_restrict_mem measurableSet_Icc)] with t ht
          exact (hf_growth t ht _ _).trans
            (mul_le_mul_of_nonneg_left (by linarith [hxn_bd n t ht]) hCf)
      _ = C_f * ((1 + R_x) * (μ (S_trunc K n)ᶜ).toReal +
            ∫ t in (S_trunc K n)ᶜ, ‖un n t‖ ∂μ) := by
          have h_c_sub : Integrable (fun _ : ℝ ↦ 1 + R_x) (μ.restrict (S_trunc K n)ᶜ) :=
            integrableOn_const (hs := measure_ne_top μ _)
          have h_u_sub : Integrable (fun t ↦ ‖un n t‖) (μ.restrict (S_trunc K n)ᶜ) :=
            Integrable.mono_measure (hu_int n) Measure.restrict_le_self
          rw [integral_const_mul, integral_add h_c_sub h_u_sub,
            setIntegral_const, smul_eq_mul, Measure.real]; ring
      _ ≤ C_f * ((1 + R_x) * (μ (S_trunc K n)ᶜ).toReal +
            (R_M * (μ (S_trunc K n)ᶜ).toReal + B / M)) := by
          gcongr; exact htail n (S_trunc K n)ᶜ (hS_meas K n).compl
      _ ≤ C_f * (1 + R_x + R_M) * (B₁ / (K : ℝ)) + C_f * B / M := by
          have : C_f * ((1 + R_x) * (μ (S_trunc K n)ᶜ).toReal +
              (R_M * (μ (S_trunc K n)ᶜ).toReal + B / M)) =
              C_f * (1 + R_x + R_M) * (μ (S_trunc K n)ᶜ).toReal + C_f * B / M := by ring
          rw [this]; gcongr
      _ ≤ ε / 2 + ε / 2 := by
          have hA1 : C_f * (1 + R_x + R_M) * (B₁ / (K : ℝ)) ≤ ε / 2 := by
            have hK_gt : 2 * (C_f * (1 + R_x + R_M) * B₁ + 1) / ε < (K : ℝ) :=
              lt_of_lt_of_le hK₀ (by exact_mod_cast (le_max_left K₀ 1).trans hK)
            have h1 : C_f * (1 + R_x + R_M) * B₁ ≤ ε / 2 * (K : ℝ) := by
              have h2 := (div_lt_iff₀ hε).mp hK_gt
              linarith
            calc C_f * (1 + R_x + R_M) * (B₁ / (K : ℝ))
                = C_f * (1 + R_x + R_M) * B₁ / (K : ℝ) := by ring
              _ ≤ ε / 2 := (div_le_iff₀ hK_pos).mpr h1
          have hA2 : C_f * B / M ≤ ε / 2 := by
            have heq : C_f * B / M = ε / 2 * (C_f * B / (C_f * B + 1)) := by
              dsimp only [M]; field_simp
            rw [heq]
            calc ε / 2 * (C_f * B / (C_f * B + 1))
                ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left
                  ((div_le_one (by positivity)).mpr (by linarith)) (half_pos hε).le
              _ = ε / 2 := mul_one _
          exact add_le_add hA1 hA2
      _ = ε := by ring
  -- `wK` is Cauchy in `L¹(μ, E)` and converges to `w_star ∈ L¹(μ, E)`.
  have hwK_cauchy : ∀ ε > 0, ∃ K₀ : ℕ, ∀ K₁ ≥ K₀, ∀ K₂ ≥ K₀,
      ∫ t in Icc a b, ‖wK K₂ t - wK K₁ t‖ ≤ ε := by
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := h_tail_v (ε / 2) (half_pos hε)
    refine ⟨K₀, fun K₁ hK₁ K₂ hK₂ ↦ ?_⟩
    refine integral_norm_le_of_forall_inner_le ((hwK_int K₂).sub (hwK_int K₁)) fun g hg hgb ↦ ?_
    have ht : Tendsto (fun j ↦ ∫ t in Icc a b, ⟪g t, vT K₂ (φ j) t - vT K₁ (φ j) t⟫) atTop
        (𝓝 (∫ t in Icc a b, ⟪g t, wK K₂ t - wK K₁ t⟫)) := by
      have hsub := (hw_weak K₂ g hg ⟨1, hgb⟩).sub (hw_weak K₁ g hg ⟨1, hgb⟩)
      refine hsub.congr' (Eventually.of_forall fun j ↦ ?_) |>.trans_eq ?_
      · have h_i : ∀ K, Integrable (fun t ↦ ⟪g t, vT K (φ j) t⟫) μ := fun K ↦
          ((MemLp.of_bound (hvT_meas K _) _ (hvT_bd K _)).integrable one_le_two).norm.mono'
            (continuous_inner.comp_aestronglyMeasurable (hg.prodMk (hvT_meas K _)))
            (hgb.mono fun t ht ↦ (norm_inner_le_norm _ _).trans (by
              simpa using mul_le_mul_of_nonneg_right ht (norm_nonneg _)))
        rw [← integral_sub (h_i K₂) (h_i K₁)]
        exact integral_congr_ae (Eventually.of_forall fun t ↦ (inner_sub_right _ _ _).symm)
      · have h_i : ∀ K, Integrable (fun t ↦ ⟪g t, wK K t⟫) μ := fun K ↦
          (hwK_int K).norm.mono'
            (continuous_inner.comp_aestronglyMeasurable
              (hg.prodMk (hwK_int K).aestronglyMeasurable))
            (hgb.mono fun t ht ↦ (norm_inner_le_norm _ _).trans (by
              simpa using mul_le_mul_of_nonneg_right ht (norm_nonneg _)))
        rw [← integral_sub (h_i K₂) (h_i K₁)]
        exact congrArg 𝓝 (integral_congr_ae
          (Eventually.of_forall fun t ↦ (inner_sub_right _ _ _).symm))
    refine le_of_tendsto ht (Eventually.of_forall fun j ↦ ?_)
    have h_diff_i : Integrable (fun t ↦ ‖vT K₂ (φ j) t - vT K₁ (φ j) t‖) μ :=
      ((MemLp.of_bound (hvT_meas K₂ _) _ (hvT_bd K₂ _)).integrable one_le_two |>.sub
        ((MemLp.of_bound (hvT_meas K₁ _) _ (hvT_bd K₁ _)).integrable one_le_two)).norm
    have h_sub_le : ∫ t in Icc a b, ⟪g t, vT K₂ (φ j) t - vT K₁ (φ j) t⟫ ≤
        ∫ t in Icc a b, ‖vT K₂ (φ j) t - vT K₁ (φ j) t‖ := by
      refine integral_mono_ae
        (h_diff_i.mono' (continuous_inner.comp_aestronglyMeasurable
            (hg.prodMk ((hvT_meas K₂ _).sub (hvT_meas K₁ _))))
          (hgb.mono fun t ht ↦ (norm_inner_le_norm _ _).trans (by
            have h1 := mul_le_mul_of_nonneg_right ht (norm_nonneg (vT K₂ (φ j) t - vT K₁ (φ j) t))
            simpa only [one_mul] using h1)))
        h_diff_i
        (hgb.mono fun t ht ↦ (le_abs_self _).trans
          ((Real.norm_eq_abs _ ▸ norm_inner_le_norm _ _).trans (by
          have h1 := mul_le_mul_of_nonneg_right ht (norm_nonneg (vT K₂ (φ j) t - vT K₁ (φ j) t))
          simpa only [one_mul] using h1)))
    have h_ind_le : ∀ t, ‖vT K₂ (φ j) t - vT K₁ (φ j) t‖ ≤
        (S_trunc K₂ (φ j))ᶜ.indicator (fun t ↦ ‖f t (xn (φ j) t) (un (φ j) t)‖) t +
        (S_trunc K₁ (φ j))ᶜ.indicator (fun t ↦ ‖f t (xn (φ j) t) (un (φ j) t)‖) t := fun t ↦ by
      by_cases h1 : t ∈ S_trunc K₁ (φ j) <;> by_cases h2 : t ∈ S_trunc K₂ (φ j)
      · simp [vT, h1, h2]
      · simp [vT, h1, h2]
      · simp [vT, h1, h2]
      · simp [vT, h1, h2]
    have h_tail_i : ∀ K, Integrable
        ((S_trunc K (φ j))ᶜ.indicator (fun t ↦ ‖f t (xn (φ j) t) (un (φ j) t)‖)) μ := fun K ↦
      (hvn_int (φ j)).norm.indicator (hS_meas K (φ j)).compl
    refine h_sub_le.trans
      ((integral_mono h_diff_i ((h_tail_i K₂).add (h_tail_i K₁)) h_ind_le).trans ?_)
    have h_add : ∫ t, ((S_trunc K₂ (φ j))ᶜ.indicator (fun s ↦ ‖f s (xn (φ j) s) (un (φ j) s)‖) t +
        (S_trunc K₁ (φ j))ᶜ.indicator (fun s ↦ ‖f s (xn (φ j) s) (un (φ j) s)‖) t) ∂μ =
        ∫ t in (S_trunc K₂ (φ j))ᶜ, ‖f t (xn (φ j) t) (un (φ j) t)‖ ∂μ +
        ∫ t in (S_trunc K₁ (φ j))ᶜ, ‖f t (xn (φ j) t) (un (φ j) t)‖ ∂μ := by
      rw [integral_add (h_tail_i K₂) (h_tail_i K₁),
        integral_indicator (hS_meas K₂ (φ j)).compl,
        integral_indicator (hS_meas K₁ (φ j)).compl]
    dsimp only [Pi.add_apply]; rw [h_add]
    linarith [hK₀ K₂ hK₂ (φ j), hK₀ K₁ hK₁ (φ j)]
  -- Extract a subsequence `K_m` with `∑ ‖wK K_{m+1} - wK K_m‖_{L¹} < ∞`, hence a.e. limit `w_star`.
  obtain ⟨Km, w_star, hKm_mono, hw_star_int, hw_ae_tend, hw_L1_err⟩ :=
    exists_l1_ae_limit_of_cauchy hwK_int hwK_cauchy
  have hw_star_am : AEStronglyMeasurable w_star μ := hw_star_int.aestronglyMeasurable
  -- Verify `x_star t = x₀ + ∫_a^t w_star s ds` for every `t ∈ [a, b]`.
  have hx_star_eq : ∀ t ∈ Icc a b, x_star t = x₀ + ∫ s in a..t, w_star s := fun t ht ↦ by
    refine ext_inner_left ℝ fun e ↦ ?_
    have h_diff_eq : ⟪e, x_star t - x₀⟫ = ∫ s in a..t, ⟪e, w_star s⟫ := by
      have h_le : ∀ ε > 0, |⟪e, x_star t - x₀⟫ - ∫ s in a..t, ⟪e, w_star s⟫| ≤ ε := fun ε hε ↦ by
        let ε' : ℝ := ε / (3 * (‖e‖ + 1))
        have hε'_pos : 0 < ε' := by positivity
        obtain ⟨K₀, hK₀⟩ := h_tail_v ε' hε'_pos
        obtain ⟨m, hm1, hm2⟩ : ∃ m, K₀ ≤ Km m ∧ 2 * (1 / 2 : ℝ) ^ m ≤ ε' := by
          obtain ⟨m₁, hm₁⟩ := exists_nat_gt (2 / ε')
          refine ⟨max K₀ m₁, (le_max_left _ _).trans (hKm_mono.id_le _), ?_⟩
          have hpow : (2 : ℝ) ^ max K₀ m₁ ≥ (max K₀ m₁ : ℝ) := by
            exact_mod_cast (Nat.lt_two_pow_self (n := max K₀ m₁)).le
          have hm1_le : (m₁ : ℝ) ≤ (max K₀ m₁ : ℝ) := by exact_mod_cast le_max_right K₀ m₁
          have hge : 2 / ε' ≤ (2 : ℝ) ^ max K₀ m₁ := hm₁.le.trans (hm1_le.trans hpow)
          rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          have := (div_le_iff₀ hε'_pos).mp hge; linarith
        let K := Km m
        let g : ℝ → E := (Ioc a t).indicator fun _ ↦ e
        have hg_am : AEStronglyMeasurable g μ :=
          aestronglyMeasurable_const.indicator measurableSet_Ioc
        have h_wk := hw_weak K g hg_am ⟨‖e‖, Eventually.of_forall fun s ↦ by
          by_cases hs : s ∈ Ioc a t <;> simp [g, hs]⟩
        have h_wk_rhs : ∫ s in Icc a b, ⟪g s, wK K s⟫ = ∫ s in a..t, ⟪e, wK K s⟫ := by
          have : (fun s ↦ ⟪g s, wK K s⟫) = (Ioc a t).indicator (fun s ↦ ⟪e, wK K s⟫) := by
            ext s; by_cases hs : s ∈ Ioc a t <;> simp [g, hs]
          rw [this, integral_indicator measurableSet_Ioc,
            Measure.restrict_restrict_of_subset
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)),
            intervalIntegral.integral_of_le ht.1]
        have h_j_lim : Tendsto (fun j ↦ ⟪e, xn (φ j) t - x₀⟫) atTop (𝓝 ⟪e, x_star t - x₀⟫) := by
          have hx_t : Tendsto (fun j ↦ xn (φ j) t) atTop (𝓝 (x_star t)) := by
            rw [Metric.tendsto_atTop]; intro δ hδ
            obtain ⟨N, hN⟩ := hx_star_unif (δ / 2) (half_pos hδ)
            refine ⟨N, fun j hj ↦ lt_of_le_of_lt (by
              rw [dist_eq_norm]
              exact hN (φ₂ (φ₃ (φ₄ j)))
                (le_trans hj ((hφ₂.comp (hφ₃.comp hφ₄)).id_le j)) t ht) (half_lt_self hδ)⟩
          exact (tendsto_const_nhds.inner (hx_t.sub tendsto_const_nhds))
        have h_j_bd : ∀ j, |⟪e, xn (φ j) t - x₀⟫ - ∫ s in Icc a b, ⟪g s, vT K (φ j) s⟫| ≤
            ‖e‖ * ε' := fun j ↦ by
          have hx_ie :=
            (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
              hab.le (hvn_int (φ j))).mp ⟨(h_adm (φ j)).1.2.2.2.1, (h_adm (φ j)).1.2.2.2.2.2.2⟩
          have h_lhs_eq : ⟪e, xn (φ j) t - x₀⟫ =
              ∫ s in Ioc a t, ⟪e, f s (xn (φ j) s) (un (φ j) s)⟫ := by
            have h1 := hx_ie t ht
            rw [(h_adm (φ j)).1.2.2.1] at h1
            rw [show xn (φ j) t - x₀ = ∫ s in a..t, f s (xn (φ j) s) (un (φ j) s) by
              rw [h1]; abel]
            have hi_s : IntegrableOn (fun s ↦ f s (xn (φ j) s) (un (φ j) s)) (Ioc a t) :=
              (hvn_int (φ j)).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
            rw [intervalIntegral.integral_of_le ht.1]
            exact ((innerSL ℝ e).integral_comp_comm hi_s).symm
          have h_rhs_eq : ∫ s in Icc a b, ⟪g s, vT K (φ j) s⟫ =
              ∫ s in Ioc a t, ⟪e, vT K (φ j) s⟫ := by
            have : (fun s ↦ ⟪g s, vT K (φ j) s⟫) =
                (Ioc a t).indicator (fun s ↦ ⟪e, vT K (φ j) s⟫) := by
              ext s; by_cases hs : s ∈ Ioc a t <;> simp [g, hs]
            rw [this, integral_indicator measurableSet_Ioc,
              Measure.restrict_restrict_of_subset
                (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))]
          have hi_f_sub : IntegrableOn (fun s ↦ ⟪e, f s (xn (φ j) s) (un (φ j) s)⟫) (Ioc a t) :=
            (innerSL ℝ e).integrable_comp
              ((hvn_int (φ j)).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
          have hi_vT_sub : IntegrableOn (fun s ↦ ⟪e, vT K (φ j) s⟫) (Ioc a t) :=
            (innerSL ℝ e).integrable_comp
              ((MemLp.of_bound (hvT_meas K _) _ (hvT_bd K _)).integrable one_le_two
                |>.mono_measure (Measure.restrict_mono_set _
                  (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))))
          rw [h_lhs_eq, h_rhs_eq, ← integral_sub hi_f_sub hi_vT_sub]
          calc |∫ s in Ioc a t, (⟪e, f s (xn (φ j) s) (un (φ j) s)⟫ - ⟪e, vT K (φ j) s⟫)|
              ≤ ∫ s in Ioc a t, |⟪e, f s (xn (φ j) s) (un (φ j) s) - vT K (φ j) s⟫| := by
                refine (abs_integral_le_integral_abs).trans_eq ?_
                exact integral_congr_ae (Eventually.of_forall fun s ↦ by
                  dsimp only; rw [← inner_sub_right])
            _ ≤ ∫ s in Ioc a t, ‖e‖ * ‖f s (xn (φ j) s) (un (φ j) s) - vT K (φ j) s‖ :=
                have h_diff_on : IntegrableOn
                    (fun s ↦ f s (xn (φ j) s) (un (φ j) s) - vT K (φ j) s) (Icc a b) :=
                  (hvn_int (φ j)).sub
                    ((MemLp.of_bound (hvT_meas K _) _ (hvT_bd K _)).integrable one_le_two)
                integral_mono_ae
                  (IntegrableOn.mono_set ((innerSL ℝ e).integrable_comp h_diff_on)
                    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).abs
                  ((IntegrableOn.mono_set h_diff_on.norm
                    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).const_mul ‖e‖)
                  (Eventually.of_forall fun s ↦ by
                    dsimp only; exact abs_real_inner_le_norm _ _)
            _ = ‖e‖ * ∫ s in Ioc a t, ‖f s (xn (φ j) s) (un (φ j) s) - vT K (φ j) s‖ :=
                integral_const_mul _ _
            _ ≤ ‖e‖ * ∫ s in (S_trunc K (φ j))ᶜ, ‖f s (xn (φ j) s) (un (φ j) s)‖ ∂μ := by
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg e)
                have h_eq_ind : (fun s ↦ ‖f s (xn (φ j) s) (un (φ j) s) - vT K (φ j) s‖) =
                    (S_trunc K (φ j))ᶜ.indicator (fun s ↦ ‖f s (xn (φ j) s) (un (φ j) s)‖) := by
                  ext s; by_cases hs : s ∈ S_trunc K (φ j) <;> simp [vT, hs]
                rw [h_eq_ind, ← integral_indicator (hS_meas K (φ j)).compl]
                exact setIntegral_mono_set
                  ((hvn_int (φ j)).norm.indicator (hS_meas K (φ j)).compl)
                  (Eventually.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
                  (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)).eventuallyLE
            _ ≤ ‖e‖ * ε' := mul_le_mul_of_nonneg_left (hK₀ K hm1 (φ j)) (norm_nonneg e)
        have h_lim_bd : |⟪e, x_star t - x₀⟫ - ∫ s in a..t, ⟪e, wK K s⟫| ≤ ‖e‖ * ε' := by
          rw [← h_wk_rhs]
          exact le_of_tendsto ((h_j_lim.sub h_wk).abs) (Eventually.of_forall h_j_bd)
        have h_tail_w : |(∫ s in a..t, ⟪e, wK K s⟫) - ∫ s in a..t, ⟪e, w_star s⟫| ≤ ‖e‖ * ε' := by
          have hi1 : IntervalIntegrable (fun s ↦ ⟪e, wK K s⟫) volume a t :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              (IntegrableOn.mono_set ((innerSL ℝ e).integrable_comp (hwK_int K))
                (Icc_subset_Icc_right ht.2))
          have hi2 : IntervalIntegrable (fun s ↦ ⟪e, w_star s⟫) volume a t :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              (IntegrableOn.mono_set ((innerSL ℝ e).integrable_comp hw_star_int)
                (Icc_subset_Icc_right ht.2))
          rw [← intervalIntegral.integral_sub hi1 hi2]
          calc |∫ s in a..t, (⟪e, wK K s⟫ - ⟪e, w_star s⟫)|
              ≤ ∫ s in a..t, |⟪e, wK K s - w_star s⟫| :=
                (intervalIntegral.abs_integral_le_integral_abs ht.1).trans_eq
                  (intervalIntegral.integral_congr fun s _ ↦ by rw [← inner_sub_right])
            _ ≤ ∫ s in a..t, ‖e‖ * ‖w_star s - wK K s‖ := by
                have h_dw : IntegrableOn (fun s ↦ wK K s - w_star s) (Icc a b) :=
                  (hwK_int K).sub hw_star_int
                have h_dw_r : IntegrableOn (fun s ↦ w_star s - wK K s) (Icc a b) :=
                  hw_star_int.sub (hwK_int K)
                refine intervalIntegral.integral_mono_ae_restrict ht.1
                  ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
                    (IntegrableOn.mono_set ((innerSL ℝ e).integrable_comp h_dw).norm
                      (Icc_subset_Icc_right ht.2)))
                  ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
                    ((IntegrableOn.mono_set h_dw_r.norm
                      (Icc_subset_Icc_right ht.2)).const_mul ‖e‖))
                  (Eventually.of_forall fun s ↦ by
                    dsimp only; rw [norm_sub_rev]; exact abs_real_inner_le_norm e _)
            _ = ‖e‖ * ∫ s in a..t, ‖w_star s - wK K s‖ := intervalIntegral.integral_const_mul _ _
            _ ≤ ‖e‖ * ∫ s in Icc a b, ‖w_star s - wK K s‖ := by
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg e)
                rw [intervalIntegral.integral_of_le ht.1]
                exact setIntegral_mono_set (hw_star_int.sub (hwK_int K)).norm
                  (Eventually.of_forall fun _ ↦ norm_nonneg _)
                  (Eventually.of_forall fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩)
            _ ≤ ‖e‖ * ε' := mul_le_mul_of_nonneg_left ((hw_L1_err m).trans hm2) (norm_nonneg e)
        calc |⟪e, x_star t - x₀⟫ - ∫ s in a..t, ⟪e, w_star s⟫|
            ≤ |⟪e, x_star t - x₀⟫ - ∫ s in a..t, ⟪e, wK K s⟫| +
              |(∫ s in a..t, ⟪e, wK K s⟫) - ∫ s in a..t, ⟪e, w_star s⟫| :=
              abs_sub_le _ (∫ s in a..t, ⟪e, wK K s⟫) _
          _ ≤ 2 * (‖e‖ * ε') := by linarith
          _ ≤ ε := by
              have h1 : ‖e‖ * ε' ≤ ε / 3 := by
                dsimp only [ε']
                calc ‖e‖ * (ε / (3 * (‖e‖ + 1)))
                    = ε / 3 * (‖e‖ / (‖e‖ + 1)) := by field_simp
                  _ ≤ ε / 3 * 1 := mul_le_mul_of_nonneg_left
                      ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
                  _ = ε / 3 := mul_one _
              linarith
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ by
        simpa using h_le ε hε))
    have h_comm : ∫ s in a..t, ⟪e, w_star s⟫ = ⟪e, ∫ s in a..t, w_star s⟫ := by
      have hi : IntervalIntegrable w_star volume a t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (IntegrableOn.mono_set hw_star_int (Icc_subset_Icc_right ht.2))
      exact (innerSL ℝ e).intervalIntegral_comp_comm hi
    rw [h_comm] at h_diff_eq
    rw [inner_sub_right] at h_diff_eq
    rw [inner_add_right]
    linarith
  have hx_star_ac_ode :
      AbsolutelyContinuousOnInterval x_star a b ∧
      ∀ᵐ t ∂μ, HasDerivAt x_star (w_star t) t :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab.le hw_star_int).mpr fun t ht ↦ by rw [hx_star_a]; exact hx_star_eq t ht
  -- Monotone convergence of `lK` to `l_star ∈ L¹(μ, ℝ)` and `aK` to `1`.
  have hlK_nn : ∀ K, ∀ᵐ t ∂μ, 0 ≤ lK K t := fun K ↦
    ae_nonneg_of_weak_nonneg
      (fun j ↦ (MemLp.of_bound (hlT_meas K _) _ (hlT_bd K _)).integrable one_le_two)
      (fun j ↦ (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
        dsimp only [lT]; by_cases h : t ∈ S_trunc K (φ j)
        · rw [indicator_of_mem h]; exact hL'_nn t ht _ _
        · rw [indicator_of_notMem h])
      (hlK_int K) (hl_weak K)
  have h_weak_sub : ∀ {g₁ g₂ : ℕ → ℝ → ℝ} {l₁ l₂ : ℝ → ℝ},
      (∀ j, Integrable (g₁ j) μ) → (∀ j, Integrable (g₂ j) μ) →
      Integrable l₁ μ → Integrable l₂ μ →
      (∀ g, AEStronglyMeasurable g μ → (∃ C, ∀ᵐ t ∂μ, ‖g t‖ ≤ C) →
        Tendsto (fun j ↦ ∫ t, g t * g₁ j t ∂μ) atTop (𝓝 (∫ t, g t * l₁ t ∂μ))) →
      (∀ g, AEStronglyMeasurable g μ → (∃ C, ∀ᵐ t ∂μ, ‖g t‖ ≤ C) →
        Tendsto (fun j ↦ ∫ t, g t * g₂ j t ∂μ) atTop (𝓝 (∫ t, g t * l₂ t ∂μ))) →
      ∀ g, AEStronglyMeasurable g μ → (∃ C, ∀ᵐ t ∂μ, ‖g t‖ ≤ C) →
        Tendsto (fun j ↦ ∫ t, g t * (g₁ j t - g₂ j t) ∂μ) atTop
          (𝓝 (∫ t, g t * (l₁ t - l₂ t) ∂μ)) :=
    fun {g₁ g₂ l₁ l₂} hg₁ hg₂ hl₁ hl₂ hw₁ hw₂ g hg ⟨C, hC⟩ ↦ by
      have h_mul : ∀ {f : ℝ → ℝ}, Integrable f μ → Integrable (fun t ↦ g t * f t) μ :=
        fun hf ↦ (hf.norm.const_mul (max C 0)).mono' (hg.mul hf.aestronglyMeasurable)
          (hC.mono fun t ht ↦ by
            rw [norm_mul]
            exact mul_le_mul (ht.trans (le_max_left _ _)) le_rfl (norm_nonneg _)
              (le_max_right _ _))
      refine ((hw₁ g hg ⟨C, hC⟩).sub (hw₂ g hg ⟨C, hC⟩) |>.congr fun j ↦ ?_).trans_eq ?_
      · rw [← integral_sub (h_mul (hg₁ j)) (h_mul (hg₂ j))]
        exact integral_congr_ae (Eventually.of_forall fun t ↦ (mul_sub _ _ _).symm)
      · rw [← integral_sub (h_mul hl₁) (h_mul hl₂)]
        exact congrArg 𝓝 (integral_congr_ae (Eventually.of_forall fun t ↦ (mul_sub _ _ _).symm))
  have hlK_mono_ae : ∀ K, ∀ᵐ t ∂μ, lK K t ≤ lK (K + 1) t := fun K ↦ by
    have hi : ∀ K' j, Integrable (lT K' (φ j)) μ :=
      fun K' j ↦ (MemLp.of_bound (hlT_meas K' _) _ (hlT_bd K' _)).integrable one_le_two
    have h := ae_nonneg_of_weak_nonneg (g := fun j t ↦ lT (K + 1) (φ j) t - lT K (φ j) t)
      (g_lim := fun t ↦ lK (K + 1) t - lK K t)
      (fun j ↦ (hi (K + 1) j).sub (hi K j))
      (fun j ↦ (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
        by_cases h1 : t ∈ S_trunc K (φ j)
        · have h2 : t ∈ S_trunc (K + 1) (φ j) :=
            show ‖un (φ j) t‖ ≤ ((K + 1 : ℕ) : ℝ) from
              le_trans h1 (by exact_mod_cast Nat.le_succ K)
          simp [lT, h1, h2]
        · by_cases h2 : t ∈ S_trunc (K + 1) (φ j) <;> simp [lT, h1, h2, hL'_nn t ht _ _])
      ((hlK_int (K + 1)).sub (hlK_int K))
      (h_weak_sub (hi (K + 1)) (hi K) (hlK_int (K + 1)) (hlK_int K) (hl_weak (K + 1)) (hl_weak K))
    exact h.mono fun _ ht ↦ sub_nonneg.mp ht
  have hlK_int_le_liminf : ∀ K, ∫ t in Icc a b, lK K t ≤
      Filter.liminf (fun j ↦ ∫ t in Icc a b, L' t (xn (φ j) t) (un (φ j) t)) atTop := fun K ↦ by
    have ht_lim := hl_weak K (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
      ⟨1, Eventually.of_forall fun _ ↦ by norm_num⟩
    have h_le : ∀ j, ∫ t in Icc a b, lT K (φ j) t ≤
        ∫ t in Icc a b, L' t (xn (φ j) t) (un (φ j) t) := fun j ↦ by
      refine integral_mono_ae ((MemLp.of_bound (hlT_meas K _) _ (hlT_bd K _)).integrable one_le_two)
        (hL'_int (φ j)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      by_cases h : t ∈ S_trunc K (φ j) <;> simp [lT, h, hL'_nn t ht _ _]
    have h_bdd_l : IsBoundedUnder (· ≥ ·) atTop
        (fun j ↦ ∫ t in Icc a b, lT K (φ j) t) :=
      ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun j ↦
        setIntegral_nonneg measurableSet_Icc fun t ht ↦ by
          dsimp only [lT]; by_cases h : t ∈ S_trunc K (φ j)
          · rw [indicator_of_mem h]; exact hL'_nn t ht _ _
          · rw [indicator_of_notMem h])⟩
    have h_bdd_r : IsBoundedUnder (· ≤ ·) atTop
        (fun j ↦ ∫ t in Icc a b, L' t (xn (φ j) t) (un (φ j) t)) :=
      ⟨B, Filter.eventually_map.mpr (Eventually.of_forall fun j ↦ hL'_int_le (φ j))⟩
    have hlim_eq : Filter.liminf (fun j ↦ ∫ t in Icc a b, lT K (φ j) t) atTop =
        ∫ t in Icc a b, lK K t := by
      have : Tendsto (fun j ↦ ∫ t in Icc a b, lT K (φ j) t) atTop (𝓝 (∫ t in Icc a b, lK K t)) := by
        simpa only [one_mul] using ht_lim
      exact this.liminf_eq
    rw [← hlim_eq]
    exact liminf_le_liminf (Eventually.of_forall h_le) h_bdd_l h_bdd_r.isCoboundedUnder_ge
  let l_enn : ℝ → ℝ≥0∞ := fun t ↦ ⨆ K : ℕ, ENNReal.ofReal (lK K t)
  have hl_enn_le : ∫⁻ t, l_enn t ∂μ ≤
      ENNReal.ofReal (Filter.liminf
        (fun j ↦ ∫ t in Icc a b, L' t (xn (φ j) t) (un (φ j) t)) atTop) := by
    have h_mono_ae : ∀ᵐ t ∂μ, Monotone fun K : ℕ ↦ ENNReal.ofReal (lK K t) :=
      (ae_all_iff.mpr hlK_mono_ae).mono fun _ ht ↦
        monotone_nat_of_le_succ fun K ↦ ENNReal.ofReal_le_ofReal (ht K)
    rw [lintegral_iSup' (fun K ↦ (hlK_int K).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      h_mono_ae]
    refine iSup_le fun K ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hlK_int K) (hlK_nn K)]
    exact ENNReal.ofReal_le_ofReal (hlK_int_le_liminf K)
  have hl_enn_lt : ∀ᵐ t ∂μ, l_enn t ≠ ∞ :=
    ae_lt_top' (AEMeasurable.iSup fun K ↦
      (hlK_int K).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      (lt_of_le_of_lt hl_enn_le ENNReal.ofReal_lt_top).ne |>.mono fun _ h ↦ h.ne
  let l_star : ℝ → ℝ := fun t ↦ (l_enn t).toReal
  have hl_star_nn : ∀ t, 0 ≤ l_star t := fun _ ↦ ENNReal.toReal_nonneg
  have hl_star_am : AEStronglyMeasurable l_star μ :=
    (AEMeasurable.iSup fun K ↦
      (hlK_int K).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      ).ennreal_toReal.aestronglyMeasurable
  have hl_star_int : IntegrableOn l_star (Icc a b) :=
    ⟨hl_star_am, lt_of_le_of_lt (by
      have h_eq : (fun t ↦ ‖l_star t‖ₑ) =ᵐ[μ] l_enn :=
        hl_enn_lt.mono fun t ht ↦ by
          dsimp only
          rw [← ofReal_norm, Real.norm_of_nonneg (hl_star_nn t)]
          exact ENNReal.ofReal_toReal ht
      rw [lintegral_congr_ae h_eq]; exact hl_enn_le) ENNReal.ofReal_lt_top⟩
  have hl_ae_tend : ∀ᵐ t ∂μ, Tendsto (fun K : ℕ ↦ lK K t) atTop (𝓝 (l_star t)) := by
    filter_upwards [ae_all_iff.mpr hlK_nn, ae_all_iff.mpr hlK_mono_ae, hl_enn_lt]
      with t hnn hmono hfin
    have h_e : Tendsto (fun K : ℕ ↦ ENNReal.ofReal (lK K t)) atTop (𝓝 (l_enn t)) :=
      tendsto_atTop_iSup (monotone_nat_of_le_succ fun K ↦ ENNReal.ofReal_le_ofReal (hmono K))
    simpa only [Function.comp_def, l_star, ENNReal.toReal_ofReal (hnn _)] using
      (ENNReal.tendsto_toReal hfin).comp h_e
  have hl_star_int_le : ∫ t in Icc a b, l_star t ≤
      Filter.liminf (fun j ↦ ∫ t in Icc a b, L' t (xn (φ j) t) (un (φ j) t)) atTop := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hl_star_int (Eventually.of_forall hl_star_nn)
    have h2 : ENNReal.ofReal (∫ t in Icc a b, l_star t) ≤
        ENNReal.ofReal (Filter.liminf
        (fun j ↦ ∫ t in Icc a b, L' t (xn (φ j) t) (un (φ j) t)) atTop) := by
      rw [h1]
      exact (lintegral_mono_ae (hl_enn_lt.mono fun t ht ↦ by
        simp [l_star, ENNReal.ofReal_toReal ht])).trans hl_enn_le
    have h_cob : IsCoboundedUnder (· ≥ ·) atTop
        (fun j ↦ ∫ t in Icc a b, L' t (xn (φ j) t) (un (φ j) t)) :=
      (show IsBoundedUnder (· ≤ ·) atTop
          (fun j ↦ ∫ t in Icc a b, L' t (xn (φ j) t) (un (φ j) t)) from
        ⟨B, Filter.eventually_map.mpr (Eventually.of_forall fun j ↦ hL'_int_le (φ j))⟩
        ).isCoboundedUnder_ge
    exact (ENNReal.ofReal_le_ofReal_iff (le_liminf_of_le h_cob
      (Eventually.of_forall fun j ↦ setIntegral_nonneg measurableSet_Icc
        fun t ht ↦ hL'_nn t ht _ _))).mp h2
  -- Show `aK K t → 1` a.e. (via `0 ≤ aK K ≤ aK (K+1) ≤ 1` and `∫ (1 - aK K) ≤ B₁ / K`).
  have ha_ae_tend : ∀ᵐ t ∂μ, Tendsto (fun K : ℕ ↦ aK K t) atTop (𝓝 1) := by
    refine ae_tendsto_one_of_weak_monotone_bounds (μ := μ) hab rfl
      (S_trunc := fun K j ↦ S_trunc K (φ j)) (B₁ := B₁)
      (fun K j ↦ hS_meas K (φ j))
      (fun K j t ht ↦ show ‖un (φ j) t‖ ≤ ((K + 1 : ℕ) : ℝ) from
        le_trans ht (by exact_mod_cast Nat.le_succ K))
      (fun K hK j ↦ ?_) haK_int ha_weak
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
    have h1 : (K : ℝ) * (μ (S_trunc K (φ j))ᶜ).toReal ≤
        ∫ t in (S_trunc K (φ j))ᶜ, ‖un (φ j) t‖ ∂μ := by
      calc (K : ℝ) * (μ (S_trunc K (φ j))ᶜ).toReal
          = ∫ _t in (S_trunc K (φ j))ᶜ, (K : ℝ) ∂μ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
        _ ≤ ∫ t in (S_trunc K (φ j))ᶜ, ‖un (φ j) t‖ ∂μ :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
              (Integrable.mono_measure (hu_int (φ j)) Measure.restrict_le_self)
              (hS_meas K (φ j)).compl fun t ht ↦ le_of_lt (lt_of_not_ge ht)
    have h2 : ∫ t in (S_trunc K (φ j))ᶜ, ‖un (φ j) t‖ ∂μ ≤ B₁ :=
      (setIntegral_le_integral (hu_int (φ j)) (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans
        (hu_int_le (φ j))
    exact (le_div_iff₀ hK_pos).mpr (by linarith)
  -- Supporting half-space argument over a countable dense family `(p, β, q) ∈ D_p × ℚ+ × ℚ`.
  let Q' : ℝ → E → Set (E × ℝ) := fun t z ↦
    {q : E × ℝ | ∃ u ∈ U_set, q.1 = f t z u ∧ L' t z u ≤ q.2}
  have hQ'_conv : ∀ t ∈ Icc a b, ∀ z : E, Convex ℝ (Q' t z) := fun t ht z ↦
    epigraph_shift_convex (hQ_conv t ht z)
  have hQ'_closed : ∀ t ∈ Icc a b, ∀ z : E, IsClosed (Q' t z) := fun t ht z ↦
    epigraph_isClosed_of_superlinear hU_closed hf_cont hL'_cont (hL'_ge_θ' t ht z)
      (by obtain ⟨R, hR1, hR⟩ := h_sup 1; exact ⟨R, hR1, fun r hr ↦ by simpa using hR r hr⟩)
  obtain ⟨dE, hdE⟩ := TopologicalSpace.exists_dense_seq E
  let halfspace_ae : ℕ → {r : ℚ // 0 < r} → ℚ → Prop := fun ip iβ iq ↦
    let p : E := dE ip
    let β : ℝ := (iβ.1 : ℝ)
    let q : ℝ := (iq : ℝ)
    let S_set : Set ℝ :=
      {t ∈ Icc a b | ∀ u ∈ U_set, ⟪p, f t (x_star t) u⟫ - β * L' t (x_star t) u ≤ q}
    ∀ᵐ t ∂μ, t ∈ S_set → ⟪p, w_star t⟫ - β * l_star t ≤ q
  have h_half_ok : ∀ ip iβ iq, halfspace_ae ip iβ iq := fun ip iβ iq ↦
    ae_halfspace_of_weak_trunc (μ := μ) rfl hf_cont hL'_cont hx_star_cont hx_star_bd
      (xn := fun j ↦ xn (φ j)) (un := fun j ↦ un (φ j))
      (fun j t ht ↦ hxn_bd (φ j) t ht)
      (fun j t ht ↦ (h_adm (φ j)).1.2.1 t ht)
      (fun ε hε ↦ by
        obtain ⟨N, hN⟩ := hx_star_unif ε hε
        exact ⟨N, fun j hj t ht ↦ hN (φ₂ (φ₃ (φ₄ j)))
          (hj.trans ((hφ₂.comp (hφ₃.comp hφ₄)).id_le j)) t ht⟩)
      hKm_mono hwK_int hlK_int haK_int hw_ae_tend hl_ae_tend ha_ae_tend
      (fun K j ↦ (MemLp.of_bound (hvT_meas K (φ₂ (φ₃ (φ₄ j)))) _
        (hvT_bd K (φ₂ (φ₃ (φ₄ j))))).integrable one_le_two)
      (fun K j ↦ (MemLp.of_bound (hlT_meas K (φ₃ (φ₄ j))) _
        (hlT_bd K (φ₃ (φ₄ j)))).integrable one_le_two)
      (fun K j ↦ (MemLp.of_bound (haT_meas K (φ₄ j)) _
        (haT_bd K (φ₄ j))).integrable one_le_two)
      hw_weak hl_weak ha_weak (dE ip) (iβ.1 : ℝ) (iq : ℝ)
  -- Conclude `(w_star t, l_star t) ∈ Q' t (x_star t)` a.e. via strict Hahn–Banach separation.
  have h_mem_Q' : ∀ᵐ t ∂μ, (w_star t, l_star t) ∈ Q' t (x_star t) := by
    have h_good : ∀ᵐ t ∂μ, ∀ (ip : ℕ) (iβ : {r : ℚ // 0 < r}) (iq : ℚ),
        (t ∈ Icc a b ∧ ∀ u ∈ U_set, ⟪dE ip, f t (x_star t) u⟫ - (iβ.1 : ℝ) * L' t (x_star t) u ≤
          (iq : ℝ)) →
        ⟪dE ip, w_star t⟫ - (iβ.1 : ℝ) * l_star t ≤ (iq : ℝ) :=
      ae_all_iff.mpr fun ip ↦ ae_all_iff.mpr fun iβ ↦ ae_all_iff.mpr fun iq ↦ h_half_ok ip iβ iq
    filter_upwards [h_good, ae_restrict_mem measurableSet_Icc] with t hgood ht
    exact mem_epigraph_of_halfspaces hdE hCf (hx_star_bd t ht) (hl_star_nn t)
      ⟨uf a, hfeas_adm.1.2.1 a (left_mem_Icc.mpr hab.le)⟩
      (hQ'_conv t ht (x_star t)) (hQ'_closed t ht (x_star t))
      (hf_growth t ht (x_star t)) (hL'_ge_θ' t ht (x_star t)) (hL'_nn t ht (x_star t)) h_sup
      (fun ip iβ iq hS ↦ hgood ip iβ iq ⟨ht, hS⟩)
  -- Extract measurable optimal control `u_opt` via unbounded Filippov selection on `↥U_set`.
  let : SigmaCompactSpace ↥U_set := hU_closed.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  let : PolishSpace ↥U_set := hU_closed.polishSpace
  let goodSet : Set ℝ := {t : ℝ | (w_star t, l_star t) ∈ Q' t (x_star t)}
  have h_ae_good : ∀ᵐ t ∂μ, t ∈ goodSet := h_mem_Q'
  have ⟨u₀_U, hu₀_U⟩ : U_set.Nonempty := ⟨uf a, hfeas_adm.1.2.1 a (left_mem_Icc.mpr hab.le)⟩
  let w_sel : ℝ → E := (hw_star_am.mk w_star)
  have hw_sel_meas : Measurable w_sel := hw_star_am.stronglyMeasurable_mk.measurable
  have hw_sel_ae : ∀ᵐ t ∂μ, w_sel t = w_star t := hw_star_am.ae_eq_mk.symm
  let l_sel : ℝ → ℝ := (hl_star_am.mk l_star)
  have hl_sel_meas : Measurable l_sel := hl_star_am.stronglyMeasurable_mk.measurable
  have hl_sel_ae : ∀ᵐ t ∂μ, l_sel t = l_star t := hl_star_am.ae_eq_mk.symm
  obtain ⟨G_m, hG_sub, hG_meas, hG_ae⟩ := exists_measurable_superset_of_null
    (show μ {t : ℝ | ¬((w_sel t, l_sel t) ∈ Q' t (x_star t))} = 0 by
      rw [← ae_iff]
      filter_upwards [h_mem_Q', hw_sel_ae, hl_sel_ae] with t hq hw hl
      rwa [hw, hl])
  let G_ok : Set ℝ := G_mᶜ
  have hG_ok_meas : MeasurableSet G_ok := hG_meas.compl
  have hG_ok_ae : ∀ᵐ t ∂μ, t ∈ G_ok := by rw [ae_iff]; simpa [G_ok] using hG_ae
  let v_in : ℝ → E := fun t ↦ if t ∈ G_ok then w_sel t else f t (x_star t) u₀_U
  let r_in : ℝ → ℝ := fun t ↦ if t ∈ G_ok then l_sel t else L' t (x_star t) u₀_U
  have hv_in_meas : Measurable v_in :=
    Measurable.ite hG_ok_meas hw_sel_meas
      (hf_cont.comp ((continuous_id.prodMk hx_star_cont).prodMk continuous_const)).measurable
  have hr_in_meas : Measurable r_in :=
    Measurable.ite hG_ok_meas hl_sel_meas
      (hL'_cont.comp ((continuous_id.prodMk hx_star_cont).prodMk continuous_const)).measurable
  have h_ex : ∀ t : ℝ, ∃ u : ↥U_set,
      f t (x_star t) u.1 = v_in t ∧ L' t (x_star t) u.1 ≤ r_in t := by
    intro t; by_cases ht : t ∈ G_ok
    · have hmem : (w_sel t, l_sel t) ∈ Q' t (x_star t) := by
        by_contra hnot; exact ht (hG_sub hnot)
      obtain ⟨u, hu, hf_u, hL_u⟩ := hmem
      exact ⟨⟨u, hu⟩, by simp [v_in, ht, hf_u.symm], by simp [r_in, ht, hL_u]⟩
    · exact ⟨⟨u₀_U, hu₀_U⟩, by simp [v_in, ht], by simp [r_in, ht]⟩
  obtain ⟨u_sub, hu_sub_meas, hu_sub_spec⟩ :=
    exists_unbounded_filippov_measurable_selection
      (f := fun t (u : ↥U_set) ↦ f t (x_star t) u.1)
      (L := fun t (u : ↥U_set) ↦ L' t (x_star t) u.1)
      (v := v_in) (r := r_in)
      (fun u ↦
        (hf_cont.comp ((continuous_id.prodMk hx_star_cont).prodMk continuous_const)).measurable)
      (fun t ↦
        hf_cont.comp ((continuous_const (y := (t, x_star t))).prodMk continuous_subtype_val))
      (fun u ↦
        (hL'_cont.comp ((continuous_id.prodMk hx_star_cont).prodMk continuous_const)).measurable)
      (fun t ↦
        hL'_cont.comp ((continuous_const (y := (t, x_star t))).prodMk continuous_subtype_val))
      hv_in_meas hr_in_meas h_ex
  let u_opt : ℝ → V := fun t ↦ (u_sub t).1
  have hu_opt_meas : Measurable u_opt := continuous_subtype_val.measurable.comp hu_sub_meas
  have hL'_opt_le : ∀ᵐ t ∂μ, L' t (x_star t) (u_opt t) ≤ l_star t := by
    filter_upwards [hG_ok_ae, hl_sel_ae] with t hok hl
    have := (hu_sub_spec t).2
    simpa [r_in, hok, hl, u_opt] using this
  have hL'_opt_int : IntegrableOn (fun t ↦ L' t (x_star t) (u_opt t)) (Icc a b) := by
    refine hl_star_int.mono'
      (hL'_cont.measurable.comp ((measurable_id.prodMk hx_star_cont.measurable).prodMk
        hu_opt_meas)).aestronglyMeasurable ?_
    filter_upwards [hL'_opt_le, ae_restrict_mem measurableSet_Icc] with t hle ht
    rw [Real.norm_of_nonneg (hL'_nn t ht _ _)]; exact hle
  have hL_opt_int : IntegrableOn (fun t ↦ L t (x_star t) (u_opt t)) (Icc a b) :=
    (hL'_opt_int.sub (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := c₀))).congr_fun
      (fun t _ ↦ by simp [L']) measurableSet_Icc
  have hadm_opt : IsConstrainedBolzaAdmissible f a b x₀ K_state K_end U_set x_star u_opt := by
    refine ⟨hu_opt_meas, fun t _ ↦ (u_sub t).2, hx_star_a, hx_star_ac_ode.1, hx_star_K,
      hx_star_end, ?_⟩
    filter_upwards [hx_star_ac_ode.2, hG_ok_ae, hw_sel_ae] with t hd hok hw
    have hfeq : f t (x_star t) (u_opt t) = w_star t := by
      have := (hu_sub_spec t).1
      simpa [v_in, hok, hw, u_opt] using this
    rwa [hfeq]
  have hcost_opt_le : bolzaCost L Φ a b x_star u_opt ≤ J_star := by
    rw [h_cost_rel x_star u_opt ⟨hadm_opt, hL_opt_int⟩]
    have h_int_opt : ∫ t in Icc a b, L' t (x_star t) (u_opt t) ≤ ∫ t in Icc a b, l_star t :=
      integral_mono_ae hL'_opt_int hl_star_int hL'_opt_le
    have h_sum_le : Φ (x_star b) +
        Filter.liminf (fun j ↦ ∫ t in Icc a b, L' t (xn (φ j) t) (un (φ j) t)) atTop ≤
        J_star + c₀ * (b - a) := by
      have hlim : Tendsto (fun j ↦ xn (φ j) b) atTop (𝓝 (x_star b)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := hx_star_unif (ε / 2) (half_pos hε)
        refine ⟨N, fun j hj ↦ lt_of_le_of_lt (by
          rw [dist_eq_norm]
          exact hN (φ₂ (φ₃ (φ₄ j)))
            (le_trans hj ((hφ₂.comp (hφ₃.comp hφ₄)).id_le j)) b (right_mem_Icc.mpr hab.le))
          (half_lt_self hε)⟩
      have h_b2 : IsBoundedUnder (· ≥ ·) atTop
          (fun j ↦ ∫ t in Icc a b, L' t (xn (φ j) t) (un (φ j) t)) :=
        ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun j ↦
          setIntegral_nonneg measurableSet_Icc fun t ht ↦ hL'_nn t ht _ _)⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hev_Φ := hlim.eventually (hΦ_lsc (x_star b) (Φ (x_star b) - ε) (by linarith))
      have h_ev_I : ∀ᶠ j in atTop, ∫ t in Icc a b, L' t (xn (φ j) t) (un (φ j) t) ≤
          (J_star + c₀ * (b - a) - Φ (x_star b) + ε) + 1 / ((φ j : ℝ) + 1) := by
        filter_upwards [hev_Φ] with j hj
        have h1 := h_cost_le (φ j)
        rw [h_cost_rel (xn (φ j)) (un (φ j)) (h_adm (φ j))] at h1
        linarith
      have h_rhs_t : Tendsto (fun j ↦ (J_star + c₀ * (b - a) - Φ (x_star b) + ε) +
          1 / ((φ j : ℝ) + 1)) atTop (𝓝 (J_star + c₀ * (b - a) - Φ (x_star b) + ε)) := by
        simpa using (tendsto_const_nhds (x := J_star + c₀ * (b - a) - Φ (x_star b) + ε)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp
            (hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄))).tendsto_atTop)
      have h_li : Filter.liminf (fun j ↦ ∫ t in Icc a b, L' t (xn (φ j) t) (un (φ j) t)) atTop ≤
          J_star + c₀ * (b - a) - Φ (x_star b) + ε := by
        rw [← h_rhs_t.liminf_eq]
        exact liminf_le_liminf h_ev_I h_b2 h_rhs_t.isCoboundedUnder_ge
      linarith
    linarith [h_int_opt, hl_star_int_le, h_sum_le]
  exact ⟨x_star, u_opt, hadm_opt, hL_opt_int, fun x u hadm hLi ↦
    hcost_opt_le.trans (csInf_le hS_bdd ⟨x, u, ⟨hadm, hLi⟩, rfl⟩)⟩

end OptimizationDynamics.OptimalControl
