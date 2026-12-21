/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.FilippovCesariAdvanced
public import OptimizationDynamics.OptimalControl.Relaxed
import OptimizationDynamics.Meta.Provenance

/-! # State-constrained and noncompact relaxed control theory (`13.13`)

Extends `OptimizationDynamics.OptimalControl.Relaxed` ([warga1972]):
1. **State- and endpoint-constrained relaxed existence**
   (`exists_constrained_relaxed_optimal_control`): global minimizer among relaxed Young-measure
   controls subject to closed path/terminal constraints and lsc terminal cost, without epigraph
   convexity.
2. **Ordinary approximation inside open state/terminal constraints**
   (`exists_ordinary_approx_in_open_constraints`).
3. **State-constrained zero relaxation gap** (`inf_ordinary_eq_min_relaxed_constrained`): under
   Warga's interior approximability / normality condition, `inf ordinary = min relaxed`.
4. **Noncompact relaxed controls** live in
   `OptimizationDynamics.OptimalControl.RelaxedNoncompact`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace OptimizationDynamics.OptimalControl

private def clampIcc (a b : ℝ) (hab : a ≤ b) (t : ℝ) : ℝ :=
  (projIcc a b hab t : ℝ)

private lemma clampIcc_mem (a b : ℝ) (hab : a ≤ b) (t : ℝ) :
    clampIcc a b hab t ∈ Icc a b :=
  (projIcc a b hab t).2

private lemma continuous_clampIcc (a b : ℝ) (hab : a ≤ b) :
    Continuous (clampIcc a b hab) :=
  continuous_subtype_val.comp continuous_projIcc

private lemma clampIcc_of_mem {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc a b) :
    clampIcc a b hab t = t :=
  congrArg Subtype.val (projIcc_of_mem hab ht)

section ConstrainedRelaxed

variable {E U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]

/-- State- and endpoint-constrained relaxed admissible pair on `[a, b]`. -/
def IsConstrainedRelaxedAdmissible (f : ℝ → E → U → E) (a b : ℝ) (x₀ : E)
    (K_state K_end : Set E) (x : ℝ → E) (ν : ℝ → ProbabilityMeasure U) : Prop :=
  IsRelaxedAdmissiblePair f a b x₀ x ν ∧ (∀ t ∈ Icc a b, x t ∈ K_state) ∧ x b ∈ K_end

/-- **State- and endpoint-constrained relaxed optimal control existence** ([warga1972]).
Extends `exists_relaxed_optimal_control` with arbitrary closed path constraint `K_state`, closed
terminal constraint `K_end`, and merely lower semicontinuous terminal cost `Φ`, without any
velocity-cost convexity assumption. Realized by a measurable Carathéodory chattering control. -/
@[main_result, cite warga1972
  "Chapter IV, Section IV.2, Existence of constrained relaxed optimal controls"]
theorem exists_constrained_relaxed_optimal_control
    (f : ℝ → E → U → E) (L : ℝ → E → U → ℝ) (Φ : E → ℝ)
    {a b : ℝ} (hab : a < b) (x₀ : E) {K_state K_end : Set E}
    (hK_state : IsClosed K_state) (hK_end : IsClosed K_end)
    {C : ℝ} (hC : 0 ≤ C)
    (hf_cont : Continuous (fun p : (ℝ × E) × U ↦ f p.1.1 p.1.2 p.2))
    (hL_cont : Continuous (fun p : (ℝ × E) × U ↦ L p.1.1 p.1.2 p.2))
    (hΦ_lsc : LowerSemicontinuous Φ)
    (hf_growth : ∀ t ∈ Icc a b, ∀ x u, ‖f t x u‖ ≤ C * (1 + ‖x‖))
    (hL_growth : ∀ t ∈ Icc a b, ∀ x u, |L t x u| ≤ C * (1 + ‖x‖))
    (hfeas : ∃ (x : ℝ → E) (ν : ℝ → ProbabilityMeasure U),
      IsConstrainedRelaxedAdmissible f a b x₀ K_state K_end x ν) :
    ∃ (x_opt : ℝ → E) (ν_opt : ℝ → ProbabilityMeasure U),
      IsConstrainedRelaxedAdmissible f a b x₀ K_state K_end x_opt ν_opt ∧
      ∀ (x : ℝ → E) (ν : ℝ → ProbabilityMeasure U),
        IsConstrainedRelaxedAdmissible f a b x₀ K_state K_end x ν →
          relaxedBolzaCost L Φ a b x_opt ν_opt ≤ relaxedBolzaCost L Φ a b x ν := by
  let m : ℕ := Module.finrank ℝ (E × ℝ) + 1
  have : NeZero m := ⟨Nat.succ_ne_zero _⟩
  let fChat : ℝ → E → ChatteringControl U m → E := chatteringDrift f
  let LChat : ℝ → E → ChatteringControl U m → ℝ := chatteringCost L
  have hfChat_cont : Continuous (fun p : (ℝ × E) × ChatteringControl U m ↦
      fChat p.1.1 p.1.2 p.2) := by
    dsimp only [fChat, chatteringDrift]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    have hw : Continuous fun p : (ℝ × E) × ChatteringControl U m ↦ p.2.1.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    have hf_i : Continuous fun p : (ℝ × E) × ChatteringControl U m ↦ f p.1.1 p.1.2 (p.2.2 i) :=
      hf_cont.comp (continuous_fst.prodMk
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))
    exact hw.smul hf_i
  have hLChat_cont : Continuous (fun p : (ℝ × E) × ChatteringControl U m ↦
      LChat p.1.1 p.1.2 p.2) := by
    dsimp only [LChat, chatteringCost]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    have hw : Continuous fun p : (ℝ × E) × ChatteringControl U m ↦ p.2.1.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    have hL_i : Continuous fun p : (ℝ × E) × ChatteringControl U m ↦ L p.1.1 p.1.2 (p.2.2 i) :=
      hL_cont.comp (continuous_fst.prodMk
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))
    exact hw.mul hL_i
  have hfChat_growth : ∀ t ∈ Icc a b, ∀ x p, ‖fChat t x p‖ ≤ C * (1 + ‖x‖) := by
    intro t ht x p
    calc ‖∑ i : Fin m, p.1.1 i • f t x (p.2 i)‖
        ≤ ∑ i : Fin m, ‖p.1.1 i • f t x (p.2 i)‖ := norm_sum_le _ _
      _ = ∑ i : Fin m, p.1.1 i * ‖f t x (p.2 i)‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (p.1.2.1 i)]
      _ ≤ ∑ i : Fin m, p.1.1 i * (C * (1 + ‖x‖)) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hf_growth t ht x (p.2 i)) (p.1.2.1 i)
      _ = (∑ i : Fin m, p.1.1 i) * (C * (1 + ‖x‖)) := (Finset.sum_mul _ _ _).symm
      _ = C * (1 + ‖x‖) := by rw [p.1.2.2, one_mul]
  have hLChat_growth : ∀ t ∈ Icc a b, ∀ x p, |LChat t x p| ≤ C * (1 + ‖x‖) := by
    intro t ht x p
    calc |∑ i : Fin m, p.1.1 i * L t x (p.2 i)|
        ≤ ∑ i : Fin m, |p.1.1 i * L t x (p.2 i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, p.1.1 i * |L t x (p.2 i)| := Finset.sum_congr rfl fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (p.1.2.1 i)]
      _ ≤ ∑ i : Fin m, p.1.1 i * (C * (1 + ‖x‖)) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hL_growth t ht x (p.2 i)) (p.1.2.1 i)
      _ = (∑ i : Fin m, p.1.1 i) * (C * (1 + ‖x‖)) := (Finset.sum_mul _ _ _).symm
      _ = C * (1 + ‖x‖) := by rw [p.1.2.2, one_mul]
  have hQ_conv : ∀ t ∈ Icc a b, ∀ x : E,
      Convex ℝ
        {q : E × ℝ | ∃ p : ChatteringControl U m, q.1 = fChat t x p ∧ LChat t x p ≤ q.2} := by
    intro t _ x
    have hrange := range_chattering_eq_convexHull (f := f) (L := L) t x
    have hset : {q : E × ℝ | ∃ p : ChatteringControl U m, q.1 = fChat t x p ∧ LChat t x p ≤ q.2} =
        {q : E × ℝ | ∃ r ∈ convexHull ℝ (range fun u : U ↦ (f t x u, L t x u)),
          q.1 = r.1 ∧ r.2 ≤ q.2} := by
      ext q; simp only [mem_ofPred_eq, ← hrange, mem_range]
      constructor
      · rintro ⟨p, h1, h2⟩; exact ⟨(fChat t x p, LChat t x p), ⟨p, rfl⟩, h1, h2⟩
      · rintro ⟨_, ⟨p, rfl⟩, h1, h2⟩; exact ⟨p, h1, h2⟩
    rw [hset]
    rintro q₁ ⟨r₁, hr₁, h1₁, h2₁⟩ q₂ ⟨r₂, hr₂, h1₂, h2₂⟩ s₁ s₂ hs₁ hs₂ hsum
    refine ⟨s₁ • r₁ + s₂ • r₂, (convex_convexHull ℝ _) hr₁ hr₂ hs₁ hs₂ hsum, ?_, ?_⟩
    · simp [h1₁, h1₂]
    · change s₁ * r₁.2 + s₂ * r₂.2 ≤ s₁ * q₁.2 + s₂ * q₂.2
      exact add_le_add (mul_le_mul_of_nonneg_left h2₁ hs₁) (mul_le_mul_of_nonneg_left h2₂ hs₂)
  -- Helper: for continuous `g : ℝ → U → ℝ` and relaxed control `ν`, `t ↦ ∫ u, g t u ∂ν t` is
  -- measurable on `[a, b]` (as a pointwise limit of piecewise-constant approximations).
  have h_real_meas : ∀ (g : ℝ → U → ℝ),
      Continuous (fun q : ℝ × U ↦ g q.1 q.2) →
      ∀ (ν : ℝ → ProbabilityMeasure U), IsRelaxedControl ν →
      Measurable (fun t : ℝ ↦ ∫ u, g (clampIcc a b hab.le t) u ∂(ν t : Measure U)) := by
    intro g hg ν hν
    let gc : ℝ → U → ℝ := fun t u ↦ g (clampIcc a b hab.le t) u
    let tn : ℕ → ℝ → ℝ := fun n t ↦
      a + (min (max (⌊((n : ℝ) + 1) * (clampIcc a b hab.le t - a) / (b - a)⌋.toNat) 0) n : ℝ) /
        ((n : ℝ) + 1) * (b - a)
    let gn : ℕ → ℝ → ℝ := fun n t ↦ ∫ u, gc (tn n t) u ∂(ν t : Measure U)
    have hgn_meas : ∀ n, Measurable (gn n) := fun n ↦ by
      let idx : ℝ → Fin (n + 1) := fun t ↦
        ⟨min (⌊((n : ℝ) + 1) * (clampIcc a b hab.le t - a) / (b - a)⌋.toNat) n, by omega⟩
      have hidx_meas : Measurable idx := by
        have h1 : Measurable fun t : ℝ ↦
            ((n : ℝ) + 1) * (clampIcc a b hab.le t - a) / (b - a) :=
          (((continuous_clampIcc a b hab.le).measurable.sub measurable_const).const_mul _)
            |>.div_const _
        have h2 : Measurable fun t : ℝ ↦
            ⌊((n : ℝ) + 1) * (clampIcc a b hab.le t - a) / (b - a)⌋ :=
          (Monotone.measurable (fun _ _ h ↦ Int.floor_mono h)).comp h1
        exact (measurable_of_countable (fun k : ℕ ↦
          (⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩ : Fin (n + 1)))).comp
          ((measurable_of_countable Int.toNat).comp h2)
      let φk : Fin (n + 1) → C(U, ℝ) := fun k ↦
        ⟨fun u ↦ gc (a + (k.val : ℝ) / ((n : ℝ) + 1) * (b - a)) u,
          hg.comp ((continuous_clampIcc a b hab.le |>.comp continuous_const).prodMk continuous_id)⟩
      have h_eq : gn n = fun t ↦ ∑ k : Fin (n + 1),
          (idx ⁻¹' {k}).indicator (fun s ↦ ∫ u, φk k u ∂(ν s : Measure U)) t := by
        ext t
        have : ∑ k : Fin (n + 1),
            (idx ⁻¹' {k}).indicator (fun s ↦ ∫ u, φk k u ∂(ν s : Measure U)) t =
            ∫ u, φk (idx t) u ∂(ν t : Measure U) := by
          trans ∑ k : Fin (n + 1), if idx t = k then ∫ u, φk k u ∂(ν t : Measure U) else 0
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases h : idx t = k <;> simp [indicator, h]
          · simp [Finset.sum_ite_eq]
        rw [this]
        dsimp only [gn, tn, φk, idx]
        congr 2; ext u; congr 1
        simp only [Nat.cast_min, max_eq_left (Nat.cast_nonneg _)]
      rw [h_eq]
      refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
      exact (hν (φk k)).indicator (hidx_meas (measurableSet_singleton k))
    have hgn_tend : ∀ t : ℝ, Tendsto (fun n ↦ gn n t) atTop
        (𝓝 (∫ u, gc t u ∂(ν t : Measure U))) := fun t ↦ by
      have hK_cpt : IsCompact (Icc a b ×ˢ (univ : Set U)) := isCompact_Icc.prod isCompact_univ
      have hgu : UniformContinuousOn (fun q : ℝ × U ↦ g q.1 q.2) (Icc a b ×ˢ univ) :=
        hK_cpt.uniformContinuousOn_of_continuous hg.continuousOn
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hgu (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < δ / (b - a) by
        exact div_pos hδ_pos (sub_pos.mpr hab))
      refine ⟨N, fun n hn ↦ ?_⟩
      have h_tn_mem : tn n t ∈ Icc a b := by
        have hba : 0 < b - a := sub_pos.mpr hab
        have hdiv_nn : 0 ≤ (min (max
            (⌊((n : ℝ) + 1) * (clampIcc a b hab.le t - a) / (b - a)⌋.toNat) 0) n : ℝ) /
            ((n : ℝ) + 1) := by positivity
        have hdiv_le : (min (max
            (⌊((n : ℝ) + 1) * (clampIcc a b hab.le t - a) / (b - a)⌋.toNat) 0) n : ℝ) /
            ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast (min_le_right _ n).trans (Nat.le_succ n)
        exact ⟨by dsimp only [tn]; nlinarith, by dsimp only [tn]; nlinarith⟩
      have h_tn_dist : |tn n t - clampIcc a b hab.le t| < δ := by
        have hba : 0 < b - a := sub_pos.mpr hab
        have hc := clampIcc_mem a b hab.le t
        let y : ℝ := ((n : ℝ) + 1) * (clampIcc a b hab.le t - a) / (b - a)
        have hy_nn : 0 ≤ y := by
          dsimp only [y]; exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hc.1)) hba.le
        have hy_le : y ≤ (n : ℝ) + 1 := by
          dsimp only [y]; rw [div_le_iff₀ hba]; nlinarith [hc.2]
        have hfl_le : (⌊y⌋.toNat : ℝ) ≤ y := by
          have h1 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
          have h2 : (0 : ℤ) ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy_nn
          have : (⌊y⌋.toNat : ℝ) = (⌊y⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h2
          linarith
        have hfl_gt : y - 1 < (⌊y⌋.toNat : ℝ) := by
          have h1 : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one y
          have h2 : (0 : ℤ) ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy_nn
          have : (⌊y⌋.toNat : ℝ) = (⌊y⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h2
          linarith
        have hk_eq : min (max ⌊y⌋.toNat 0) n = min ⌊y⌋.toNat n := by simp
        have h_diff_le : |(min ⌊y⌋.toNat n : ℝ) - y| ≤ 1 := by
          rw [abs_le]; constructor
          · by_cases hle : (⌊y⌋.toNat : ℝ) ≤ (n : ℝ)
            · rw [min_eq_left hle]; linarith
            · rw [min_eq_right (le_of_not_ge hle)]
              linarith
          · have : min (⌊y⌋.toNat : ℝ) (n : ℝ) ≤ (⌊y⌋.toNat : ℝ) := min_le_left _ _
            linarith
        have h_val : tn n t - clampIcc a b hab.le t =
            ((min ⌊y⌋.toNat n : ℝ) - y) / ((n : ℝ) + 1) * (b - a) := by
          dsimp only [tn, y]
          have hmax0 : max (⌊((n : ℝ) + 1) * (clampIcc a b hab.le t - a) / (b - a)⌋.toNat : ℝ) 0 =
              (⌊((n : ℝ) + 1) * (clampIcc a b hab.le t - a) / (b - a)⌋.toNat : ℝ) :=
            max_eq_left (Nat.cast_nonneg _)
          rw [hmax0]; field_simp; ring
        rw [h_val, abs_mul, abs_div, abs_of_pos hba,
          abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        calc |(min ⌊y⌋.toNat n : ℝ) - y| / ((n : ℝ) + 1) * (b - a)
            ≤ 1 / ((n : ℝ) + 1) * (b - a) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right h_diff_le (by positivity)) hba.le
          _ ≤ 1 / ((N : ℝ) + 1) * (b - a) :=
              mul_le_mul_of_nonneg_right
                (one_div_le_one_div_of_le (by positivity)
                  (by exact_mod_cast Nat.succ_le_succ hn)) hba.le
          _ < δ / (b - a) * (b - a) := mul_lt_mul_of_pos_right hN hba
          _ = δ := div_mul_cancel₀ _ hba.ne'
      have h_int_n : Integrable (fun u ↦ gc (tn n t) u) (ν t : Measure U) :=
        (hg.comp (((continuous_clampIcc a b hab.le).comp continuous_const).prodMk continuous_id))
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h_int_t : Integrable (fun u ↦ gc t u) (ν t : Measure U) :=
        (hg.comp (((continuous_clampIcc a b hab.le).comp continuous_const).prodMk continuous_id))
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [Real.dist_eq, show gn n t - ∫ u, gc t u ∂(ν t : Measure U) =
          ∫ u, (gc (tn n t) u - gc t u) ∂(ν t : Measure U) from (integral_sub h_int_n h_int_t).symm]
      calc |∫ u, (gc (tn n t) u - gc t u) ∂(ν t : Measure U)|
          ≤ ∫ u, |gc (tn n t) u - gc t u| ∂(ν t : Measure U) := abs_integral_le_integral_abs
        _ ≤ ∫ _u, (ε / 2) ∂(ν t : Measure U) := by
            refine integral_mono (h_int_n.sub h_int_t).abs (integrable_const _) fun u ↦ ?_
            have hd := hδ (tn n t, u) ⟨h_tn_mem, mem_univ u⟩
              (clampIcc a b hab.le t, u) ⟨clampIcc_mem a b hab.le t, mem_univ u⟩
              (by rw [Prod.dist_eq, dist_self, max_lt_iff]
                  exact ⟨by simpa [Real.dist_eq] using h_tn_dist, hδ_pos⟩)
            have hc_eq : gc (tn n t) u = g (tn n t) u := by
              dsimp only [gc]; rw [clampIcc_of_mem hab.le h_tn_mem]
            rw [hc_eq]; exact (Real.dist_eq _ _ ▸ hd.le)
        _ = ε / 2 := by simp [Measure.real]
        _ < ε := half_lt_self hε
    exact measurable_of_tendsto_metrizable hgn_meas (tendsto_pi_nhds.mpr hgn_tend)
  have h_realize : ∀ (x : ℝ → E) (ν : ℝ → ProbabilityMeasure U),
      IsConstrainedRelaxedAdmissible f a b x₀ K_state K_end x ν →
      ∃ p : ℝ → ChatteringControl U m,
        IsConstrainedBolzaAdmissible fChat a b x₀ K_state K_end univ x p ∧
        bolzaCost LChat Φ a b x p ≤ relaxedBolzaCost L Φ a b x ν := by
    intro x ν ⟨hadm, hK, hEnd⟩
    let : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    let u₀ : ChatteringControl U m :=
      ⟨⟨fun i ↦ if i.val = 0 then 1 else 0,
        fun i ↦ by dsimp only; split_ifs <;> norm_num,
        by simp [Finset.sum_ite_eq']⟩, fun _ ↦ Classical.arbitrary U⟩
    have hx_cont : ContinuousOn x (Icc a b) := by
      simpa only [uIcc_of_le hab.le] using hadm.2.2.1.continuousOn
    let xC : C(Icc a b, E) := ⟨fun t ↦ x t.1, continuousOn_iff_continuous_domRestrict.mp hx_cont⟩
    let xExt : ℝ → E := IccExtend hab.le xC
    have hxExt_cont : Continuous xExt := xC.continuous.Icc_extend'
    let v_raw : ℝ → E := fun t ↦
      ∫ u, f (clampIcc a b hab.le t) (xExt (clampIcc a b hab.le t)) u ∂(ν t : Measure U)
    let l_raw : ℝ → ℝ := fun t ↦
      ∫ u, L (clampIcc a b hab.le t) (xExt (clampIcc a b hab.le t)) u ∂(ν t : Measure U)
    have h_ex_pt : ∀ t ∈ Icc a b, ∃ p : ChatteringControl U m,
        (fChat t (x t) p, LChat t (x t) p) =
          (relaxedDrift f ν t (x t), relaxedCost L ν t (x t)) := by
      intro t ht
      have hmem := relaxed_velocity_mem_convexHull hf_cont hL_cont t (x t) (ν t)
      have hrange := range_chattering_eq_convexHull (f := f) (L := L) t (x t)
      rw [← hrange] at hmem
      obtain ⟨p, hp⟩ := hmem
      exact ⟨p, hp⟩
    -- Build measurable representatives of `v_raw` and `l_raw` via `IsRelaxedControl`
    let f_cur : ℝ → ChatteringControl U m → E := fun t p ↦ fChat t (xExt t) p
    let L_cur : ℝ → ChatteringControl U m → ℝ := fun t p ↦ LChat t (xExt t) p
    have hf_cur_m : ∀ p, Measurable (fun t ↦ f_cur t p) := fun p ↦
      (hfChat_cont.comp ((continuous_id.prodMk hxExt_cont).prodMk continuous_const)).measurable
    have hL_cur_m : ∀ p, Measurable (fun t ↦ L_cur t p) := fun p ↦
      (hLChat_cont.comp ((continuous_id.prodMk hxExt_cont).prodMk continuous_const)).measurable
    have hf_cur_c : ∀ t, Continuous (fun p ↦ f_cur t p) := fun t ↦
      hfChat_cont.comp ((continuous_const (y := (t, xExt t))).prodMk continuous_id)
    have hL_cur_c : ∀ t, Continuous (fun p ↦ L_cur t p) := fun t ↦
      hLChat_cont.comp ((continuous_const (y := (t, xExt t))).prodMk continuous_id)
    have hv_raw_m : Measurable v_raw := by
      let bE := stdOrthonormalBasis ℝ E
      have h_eq : v_raw = fun t ↦ ∑ i, (∫ u, ⟪bE i,
          f (clampIcc a b hab.le t) (xExt (clampIcc a b hab.le t)) u⟫
          ∂(ν t : Measure U)) • bE i := by
        ext t
        have h_repr := (bE.sum_repr' (v_raw t)).symm
        rw [h_repr]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        dsimp only [v_raw]
        exact (ContinuousLinearMap.integral_comp_comm (innerSL ℝ (bE i))
          ((hf_cont.comp
            ((continuous_const (y := (clampIcc a b hab.le t, xExt (clampIcc a b hab.le t)))).prodMk
              continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))).symm
      rw [h_eq]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      exact (h_real_meas (fun t u ↦ ⟪bE i, f t (xExt t) u⟫)
        (continuous_const.inner
          (hf_cont.comp ((continuous_fst.prodMk (hxExt_cont.comp continuous_fst)).prodMk
            continuous_snd))) ν hadm.1).smul_const (bE i)
    have hl_raw_m : Measurable l_raw :=
      h_real_meas (fun t u ↦ L t (xExt t) u)
        (hL_cont.comp
          ((continuous_fst.prodMk (hxExt_cont.comp continuous_fst)).prodMk continuous_snd))
        ν hadm.1
    let v_sel : ℝ → E := fun t ↦ if t ∈ Icc a b then v_raw t else f_cur t u₀
    let l_sel : ℝ → ℝ := fun t ↦ if t ∈ Icc a b then l_raw t else L_cur t u₀
    have hex_sel : ∀ t : ℝ, ∃ p : ChatteringControl U m,
        f_cur t p = v_sel t ∧ L_cur t p ≤ l_sel t := by
      intro t
      by_cases ht : t ∈ Icc a b
      · obtain ⟨p, hp⟩ := h_ex_pt t ht
        have hx_eq : xExt t = x t := IccExtend_of_mem hab.le xC ht
        have hc_eq : clampIcc a b hab.le t = t := clampIcc_of_mem hab.le ht
        refine ⟨p, ?_, ?_⟩
        · have hf1 := congrArg Prod.fst hp
          dsimp only [v_sel, f_cur, v_raw, relaxedDrift] at hf1 ⊢
          rw [ite_eq_left ht, hc_eq, hx_eq]; exact hf1
        · have hf2 := (congrArg Prod.snd hp).le
          dsimp only [l_sel, L_cur, l_raw, relaxedCost] at hf2 ⊢
          rw [ite_eq_left ht, hc_eq, hx_eq]; exact hf2
      · refine ⟨u₀, ?_, ?_⟩
        · dsimp only [v_sel]; rw [ite_eq_right ht]
        · dsimp only [l_sel]; rw [ite_eq_right ht]
    obtain ⟨p, hp_meas, hp_spec⟩ :=
      filippov_measurable_selection (f := f_cur) (L := L_cur) (v := v_sel) (r := l_sel)
        hf_cur_m hf_cur_c hL_cur_m hL_cur_c
        (Measurable.ite measurableSet_Icc hv_raw_m (hf_cur_m u₀))
        (Measurable.ite measurableSet_Icc hl_raw_m (hL_cur_m u₀)) hex_sel
    refine ⟨p, ⟨hp_meas, fun _ _ ↦ mem_univ _, hadm.2.1, hadm.2.2.1, hK, hEnd, ?_⟩, ?_⟩
    · filter_upwards [hadm.2.2.2, ae_restrict_mem measurableSet_Icc] with t hdt ht
      have hfp := (hp_spec t).1
      have hx_eq : xExt t = x t := IccExtend_of_mem hab.le xC ht
      have hc_eq : clampIcc a b hab.le t = t := clampIcc_of_mem hab.le ht
      simp only [v_sel, ht, ↓reduceIte, f_cur, v_raw, hx_eq, hc_eq] at hfp
      rwa [hfp]
    · simp only [bolzaCost, relaxedBolzaCost]
      refine add_le_add_right ?_ _
      have hR_bd : ∃ R ≥ 0, ∀ t ∈ Icc a b, ‖x t‖ ≤ R := by
        obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hx_cont.norm).bddAbove
        exact ⟨max R 0, le_max_right _ _, fun t ht ↦ (hR ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩
      obtain ⟨Rx, hRx_nn, hRx⟩ := hR_bd
      have hL_p_int : IntegrableOn (fun t ↦ LChat t (x t) (p t)) (Icc a b) := by
        have ham : AEStronglyMeasurable (fun t ↦ LChat t (x t) (p t))
            (volume.restrict (Icc a b)) :=
          (hLChat_cont.measurable.comp_aemeasurable
            ((aemeasurable_id.prodMk
              (hx_cont.aestronglyMeasurable measurableSet_Icc).aemeasurable).prodMk
              hp_meas.aemeasurable)).aestronglyMeasurable
        exact (integrableOn_const (C := C * (1 + Rx)) (hs := measure_Icc_lt_top.ne)).mono' ham
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
              rw [Real.norm_eq_abs]
              exact (hLChat_growth t ht _ _).trans
                (mul_le_mul_of_nonneg_left (add_le_add_right (hRx t ht) 1) hC))
      have hL_ν_int : IntegrableOn (fun t ↦ relaxedCost L ν t (x t)) (Icc a b) := by
        have h_ae : (fun t ↦ relaxedCost L ν t (x t)) =ᵐ[volume.restrict (Icc a b)] l_raw := by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          dsimp only [l_raw, relaxedCost]
          rw [clampIcc_of_mem hab.le ht]
          congr 1; ext u; rw [show xExt t = x t from IccExtend_of_mem hab.le xC ht]
        refine (integrableOn_const (C := C * (1 + Rx)) (hs := measure_Icc_lt_top.ne)).mono'
          (hl_raw_m.aestronglyMeasurable.congr h_ae.symm) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs]
        have h_int_t : Integrable (fun u ↦ L t (x t) u) (ν t : Measure U) :=
          (hL_cont.comp ((continuous_const (y := (t, x t))).prodMk
            continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        calc |∫ u, L t (x t) u ∂(ν t : Measure U)|
            ≤ ∫ u, |L t (x t) u| ∂(ν t : Measure U) := abs_integral_le_integral_abs
          _ ≤ ∫ _u, C * (1 + Rx) ∂(ν t : Measure U) :=
              integral_mono h_int_t.abs (integrable_const _) fun u ↦
                (hL_growth t ht _ u).trans
                  (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hRx t ht)) hC)
          _ = C * (1 + Rx) := by simp [Measure.real]
      refine intervalIntegral.integral_mono_ae_restrict hab.le
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hL_p_int)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hL_ν_int) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hLp := (hp_spec t).2
      have hx_eq : xExt t = x t := IccExtend_of_mem hab.le xC ht
      have hc_eq : clampIcc a b hab.le t = t := clampIcc_of_mem hab.le ht
      dsimp only [l_sel, L_cur, l_raw, relaxedCost] at hLp ⊢
      rwa [ite_eq_left ht, hc_eq, hx_eq] at hLp
  obtain ⟨x_f, ν_f, hfeas_f⟩ := hfeas
  obtain ⟨p_f, hp_f, _⟩ := h_realize x_f ν_f hfeas_f
  obtain ⟨x_opt, p_opt, hopt, hmin⟩ :=
    exists_constrained_filippov_cesari_optimal_control fChat LChat Φ hab x₀ hK_state hK_end hC
      hfChat_cont hLChat_cont hΦ_lsc hfChat_growth hLChat_growth hQ_conv ⟨x_f, p_f, hp_f⟩
  let ν_opt : ℝ → ProbabilityMeasure U := fun t ↦ chatteringMeasure (p_opt t)
  have h_int_chat_E : ∀ (q : ChatteringControl U m) (g : U → E), Continuous g →
      ∫ u, g u ∂(chatteringMeasure q : Measure U) = ∑ i : Fin m, q.1.1 i • g (q.2 i) := by
    intro q g hg
    dsimp only [chatteringMeasure, ProbabilityMeasure.coe_mk]
    rw [integral_finsetSum_measure fun i _ ↦
      ((hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_measure
        ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (q.1.2.1 i), integral_dirac]
  have h_int_chat_R : ∀ (q : ChatteringControl U m) (g : U → ℝ), Continuous g →
      ∫ u, g u ∂(chatteringMeasure q : Measure U) = ∑ i : Fin m, q.1.1 i * g (q.2 i) := by
    intro q g hg
    dsimp only [chatteringMeasure, ProbabilityMeasure.coe_mk]
    rw [integral_finsetSum_measure fun i _ ↦
      ((hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_measure
        ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (q.1.2.1 i), integral_dirac, smul_eq_mul]
  refine ⟨x_opt, ν_opt, ⟨⟨isRelaxedControl_chattering hopt.1, hopt.2.2.1, hopt.2.2.2.1, ?_⟩,
    hopt.2.2.2.2.1, hopt.2.2.2.2.2.1⟩, fun x ν hadm ↦ ?_⟩
  · filter_upwards [hopt.2.2.2.2.2.2, ae_restrict_mem measurableSet_Icc] with t hdt ht
    have heq : relaxedDrift f ν_opt t (x_opt t) = fChat t (x_opt t) (p_opt t) := by
      dsimp only [relaxedDrift, ν_opt, fChat, chatteringDrift]
      exact h_int_chat_E (p_opt t) (fun u ↦ f t (x_opt t) u)
        (hf_cont.comp ((continuous_const (y := (t, x_opt t))).prodMk continuous_id))
    rwa [heq]
  · obtain ⟨p, hp, hcost_eq⟩ := h_realize x ν hadm
    have heq_opt : relaxedBolzaCost L Φ a b x_opt ν_opt = bolzaCost LChat Φ a b x_opt p_opt := by
      simp only [relaxedBolzaCost, bolzaCost]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [relaxedCost, ν_opt, LChat, chatteringCost]
      exact h_int_chat_R (p_opt t) (fun u ↦ L t (x_opt t) u)
        (hL_cont.comp ((continuous_const (y := (t, x_opt t))).prodMk continuous_id))
    rw [heq_opt]
    exact (hmin x p hp).trans hcost_eq

/-- **Ordinary control approximation inside open state and terminal constraints** ([warga1972]).
If a relaxed admissible trajectory `(x, ν)` stays strictly inside an open path constraint set
`G_state` on `[a, b]` and terminates inside an open set `G_end`, then for every `ε > 0` there is an
ordinary admissible pair `(y, u)` remaining inside `G_state`, terminating inside `G_end`, and
approximating `(x, ν)` within `ε` in both uniform trajectory distance and Bolza cost. -/
@[main_result, cite warga1972
  "Chapter IV, Section IV.3, Approximation of strictly feasible relaxed trajectories"]
theorem exists_ordinary_approx_in_open_constraints
    (f : ℝ → E → U → E) (L : ℝ → E → U → ℝ) (Φ : E → ℝ)
    {a b : ℝ} (hab : a < b) (x₀ : E) {C L_x : ℝ} (hC : 0 ≤ C) (hLx : 0 ≤ L_x)
    (hf_cont : Continuous (fun p : (ℝ × E) × U ↦ f p.1.1 p.1.2 p.2))
    (hL_cont : Continuous (fun p : (ℝ × E) × U ↦ L p.1.1 p.1.2 p.2))
    (hΦ_cont : Continuous Φ)
    (hf_growth : ∀ t ∈ Icc a b, ∀ x u, ‖f t x u‖ ≤ C * (1 + ‖x‖))
    (hf_lip : ∀ t ∈ Icc a b, ∀ x₁ x₂ u, ‖f t x₁ u - f t x₂ u‖ ≤ L_x * ‖x₁ - x₂‖)
    {G_state G_end : Set E} (hG_state : IsOpen G_state) (hG_end : IsOpen G_end)
    {x : ℝ → E} {ν : ℝ → ProbabilityMeasure U}
    (hadm : IsRelaxedAdmissiblePair f a b x₀ x ν)
    (hx_state : ∀ t ∈ Icc a b, x t ∈ G_state)
    (hx_end : x b ∈ G_end)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (y : ℝ → E) (u : ℝ → U),
      IsBolzaAdmissiblePair f a b x₀ y u ∧
      (∀ t ∈ Icc a b, y t ∈ G_state) ∧ y b ∈ G_end ∧
      (∀ t ∈ Icc a b, ‖y t - x t‖ ≤ ε) ∧
      |bolzaCost L Φ a b y u - relaxedBolzaCost L Φ a b x ν| ≤ ε := by
  have hx_cont : ContinuousOn x (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hadm.2.2.1.continuousOn
  have hK_cpt : IsCompact (x '' Icc a b) := isCompact_Icc.image_of_continuousOn hx_cont
  have hK_ne : (x '' Icc a b).Nonempty := ⟨x a, a, left_mem_Icc.mpr hab.le, rfl⟩
  have hδ₁ : ∃ δ₁ > 0, ∀ t ∈ Icc a b, closedBall (x t) δ₁ ⊆ G_state := by
    rcases G_stateᶜ.eq_empty_or_nonempty with hGc | hGc_ne
    · have : G_state = univ := by simpa [Set.compl_empty_iff] using hGc
      exact ⟨1, zero_lt_one, fun _ _ ↦ by simp [this]⟩
    · have hd_cont : ContinuousOn (fun z ↦ infDist z G_stateᶜ) (x '' Icc a b) :=
        (continuous_infDist_pt G_stateᶜ).continuousOn
      obtain ⟨z₀, hz₀, hz_min⟩ := hK_cpt.exists_isMinOn hK_ne hd_cont
      have hz_pos : 0 < infDist z₀ G_stateᶜ := by
        obtain ⟨t₀, ht₀, rfl⟩ := hz₀
        exact (hG_state.isClosed_compl.notMem_iff_infDist_pos hGc_ne).mp
          (not_not.mpr (hx_state t₀ ht₀))
      refine ⟨infDist z₀ G_stateᶜ / 2, half_pos hz_pos, fun t ht y hy ↦ ?_⟩
      by_contra hnot
      have h1 : infDist (x t) G_stateᶜ ≤ dist (x t) y := infDist_le_dist_of_mem hnot
      have h2 : dist (x t) y ≤ infDist z₀ G_stateᶜ / 2 := by
        simpa [mem_closedBall, dist_comm] using hy
      have h3 : infDist z₀ G_stateᶜ ≤ infDist (x t) G_stateᶜ := hz_min ⟨t, ht, rfl⟩
      linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := hδ₁
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.isOpen_iff.mp hG_end (x b) hx_end
  let δ : ℝ := min ε (min δ₁ (δ₂ / 2))
  have hδ_pos : 0 < δ := lt_min hε (lt_min hδ₁_pos (half_pos hδ₂_pos))
  obtain ⟨y, u, hadm_y, hy_dist, hy_cost⟩ := exists_ordinary_approximation_of_relaxed f L Φ hab
    x₀ hC hLx hf_cont hL_cont hΦ_cont hf_growth hf_lip hadm hδ_pos
  refine ⟨y, u, hadm_y, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_, ?_⟩
  · exact hδ₁_sub t ht (by
      rw [mem_closedBall, dist_eq_norm]
      exact (hy_dist t ht).trans ((min_le_right _ _).trans (min_le_left _ _)))
  · exact hδ₂_sub (by
      rw [mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt ((hy_dist b (right_mem_Icc.mpr hab.le)).trans
        ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self hδ₂_pos))
  · exact (hy_dist t ht).trans (min_le_left _ _)
  · exact hy_cost.trans (min_le_left _ _)

/-- **State-constrained zero relaxation gap theorem** ([warga1972]).
If a constrained relaxed optimal pair `(x_opt, ν_opt)` can be approximated in Bolza cost by relaxed
admissible pairs remaining strictly inside `interior K_state` and ending inside `interior K_end`
(Warga's interior approximability / normality condition), then the infimum over ordinary
constrained Bolza pairs equals the relaxed minimum. -/
@[main_result, cite warga1972
  "Chapter IV, Section IV.3, Zero relaxation gap under state constraints"]
theorem inf_ordinary_eq_min_relaxed_constrained
    (f : ℝ → E → U → E) (L : ℝ → E → U → ℝ) (Φ : E → ℝ)
    {a b : ℝ} (hab : a < b) (x₀ : E) {C L_x : ℝ} (hC : 0 ≤ C) (hLx : 0 ≤ L_x)
    (hf_cont : Continuous (fun p : (ℝ × E) × U ↦ f p.1.1 p.1.2 p.2))
    (hL_cont : Continuous (fun p : (ℝ × E) × U ↦ L p.1.1 p.1.2 p.2))
    (hΦ_cont : Continuous Φ)
    (hf_growth : ∀ t ∈ Icc a b, ∀ x u, ‖f t x u‖ ≤ C * (1 + ‖x‖))
    (hf_lip : ∀ t ∈ Icc a b, ∀ x₁ x₂ u, ‖f t x₁ u - f t x₂ u‖ ≤ L_x * ‖x₁ - x₂‖)
    {K_state K_end : Set E}
    {x_opt : ℝ → E} {ν_opt : ℝ → ProbabilityMeasure U}
    (_hadm_opt : IsConstrainedRelaxedAdmissible f a b x₀ K_state K_end x_opt ν_opt)
    (hmin_opt : ∀ (x : ℝ → E) (ν : ℝ → ProbabilityMeasure U),
      IsConstrainedRelaxedAdmissible f a b x₀ K_state K_end x ν →
        relaxedBolzaCost L Φ a b x_opt ν_opt ≤ relaxedBolzaCost L Φ a b x ν)
    (h_normality : ∀ ε > 0, ∃ (x : ℝ → E) (ν : ℝ → ProbabilityMeasure U),
      IsRelaxedAdmissiblePair f a b x₀ x ν ∧
      (∀ t ∈ Icc a b, x t ∈ interior K_state) ∧ x b ∈ interior K_end ∧
      relaxedBolzaCost L Φ a b x ν ≤ relaxedBolzaCost L Φ a b x_opt ν_opt + ε) :
    sInf {c : ℝ | ∃ (y : ℝ → E) (u : ℝ → U),
      IsConstrainedBolzaAdmissible f a b x₀ K_state K_end univ y u ∧
        c = bolzaCost L Φ a b y u} =
      relaxedBolzaCost L Φ a b x_opt ν_opt := by
  let S : Set ℝ := {c : ℝ | ∃ (y : ℝ → E) (u : ℝ → U),
    IsConstrainedBolzaAdmissible f a b x₀ K_state K_end univ y u ∧
      c = bolzaCost L Φ a b y u}
  have hlow : ∀ c ∈ S, relaxedBolzaCost L Φ a b x_opt ν_opt ≤ c := by
    rintro c ⟨y, u, hadm_y, rfl⟩
    have hbolza : IsBolzaAdmissiblePair f a b x₀ y u :=
      ⟨hadm_y.1, hadm_y.2.2.1, hadm_y.2.2.2.1, hadm_y.2.2.2.2.2.2⟩
    have hcost_eq : bolzaCost L Φ a b y u =
        relaxedBolzaCost L Φ a b y (fun t ↦ ⟨Measure.dirac (u t), inferInstance⟩) := by
      simp only [bolzaCost, relaxedBolzaCost, relaxedCost, ProbabilityMeasure.coe_mk]
      congr 1
      exact intervalIntegral.integral_congr fun t _ ↦
        (integral_dirac (fun w ↦ L t (y t) w) (u t)).symm
    rw [hcost_eq]
    exact hmin_opt y _ ⟨isRelaxedAdmissiblePair_dirac hbolza, hadm_y.2.2.2.2.1, hadm_y.2.2.2.2.2.1⟩
  have happrox : ∀ ε > 0, ∃ c ∈ S, c ≤ relaxedBolzaCost L Φ a b x_opt ν_opt + ε := by
    intro ε hε
    obtain ⟨x, ν, hadm_x, hx_int, hx_end, hJ⟩ := h_normality (ε / 2) (half_pos hε)
    obtain ⟨y, u, hadm_y, hy_int, hy_end, _, hy_cost⟩ :=
      exists_ordinary_approx_in_open_constraints f L Φ hab x₀ hC hLx hf_cont hL_cont hΦ_cont
        hf_growth hf_lip isOpen_interior isOpen_interior hadm_x hx_int hx_end (half_pos hε)
    refine ⟨bolzaCost L Φ a b y u, ⟨y, u, ⟨hadm_y.1, fun _ _ ↦ mem_univ _, hadm_y.2.1,
      hadm_y.2.2.1, fun t ht ↦ interior_subset (hy_int t ht), interior_subset hy_end,
      hadm_y.2.2.2⟩, rfl⟩, ?_⟩
    linarith [(abs_le.mp hy_cost).2]
  obtain ⟨c₀, hc₀, _⟩ := happrox 1 zero_lt_one
  have hS_ne : S.Nonempty := ⟨c₀, hc₀⟩
  have hS_bdd : BddBelow S := ⟨relaxedBolzaCost L Φ a b x_opt ν_opt, hlow⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_csInf hS_ne hlow)
  obtain ⟨c, hc, hcle⟩ := happrox ε hε
  exact (csInf_le hS_bdd hc).trans hcle

end ConstrainedRelaxed

end OptimizationDynamics.OptimalControl
