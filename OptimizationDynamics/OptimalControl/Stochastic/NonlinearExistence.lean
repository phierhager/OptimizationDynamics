/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Probability.Multidim.NonautonomousSDE
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Nonlinear finite- and discounted infinite-horizon stochastic control existence (`16.06`)

This module extends the linear-quadratic existence results in `RelaxedAndExistence` to nonlinear
convex coercive Bolza functionals coupled directly to multidimensional controlled Wiener SDEs and to
genuine `e^{-ρt}`-weighted discounted infinite-horizon `L²_ρ` Hilbert spaces:

* `exists_optimal_nonlinear_control_hilbert`: direct-method existence in any real reflexive Hilbert
  space `H` for any convex coercive lower-semicontinuous (`∀ c, IsClosed {u ∈ K | J u ≤ c}`)
  functional `J : H → ℝ` on a nonempty closed convex set `K ⊆ H`.
* `isClosed_sublevel_bochner_integral`: Fatou lower semicontinuity on `L²(ν)` for any continuous
  lower-bounded integrand `ℓ` with quadratic upper growth.
* `LinearControlledMultiSDEData`, `linearControlledMultiStateCLM`,
  `linearControlledMultiTerminalCLM`: bounded linear control-to-state and control-to-terminal
  operators for multidimensional linear-affine controlled Wiener SDEs
  `dX_t = (A X_t + B u_t) dt + ∑_j (C_j X_t + D_j u_t) dW^j_t`.
* `exists_optimal_nonlinear_sde_bolza_control`: existence of a global optimal control `u* ∈ K`
  minimizing the actual Bochner-integral Bolza objective
  `J(u) = E[∫₀ᵀ ℓ(X^u_t, u_t) dt + g(X^u_T)]` coupled directly to the multidimensional controlled
  Wiener SDE trajectory `X^u`.
* `expTimeMeasure` & `exists_optimal_discounted_infinite_horizon_control`: genuine
  `e^{-ρt} dt`-weighted measure (`ρ > 0`, total mass `1 / ρ`), discounted Hilbert space `L²_ρ`,
  and existence for discounted infinite-horizon nonlinear convex coercive Bolza functionals.
* `isMinOn_nonconvex_relaxed_young_compact`: auxiliary weak-* attainment helper on compact Young
  probability-measure spaces `ProbabilityMeasure U`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.ItoIntegralL2 (timeMeasure)
open OptimizationDynamics.Probability.Multidim
open scoped ENNReal NNReal BoundedContinuousFunction

namespace OptimizationDynamics.OptimalControl.Stochastic

section HilbertDirectMethod

/-- **16.06 Direct-method existence for nonlinear convex coercive l.s.c. functionals on real
Hilbert spaces.**
Let `H` be a real reflexive Hilbert space, `K ⊆ H` nonempty and closed, and `J : H → ℝ` convex on
`K`, lower semicontinuous on `K` (`∀ c, IsClosed {u ∈ K | J u ≤ c}`), and coercive on `K`. Then `J`
attains its global minimum on `K`. This differs from Chapter 2, Theorem 5.2 of [yongzhou1999] by
proving weak-compactness attainment directly in `toWeakSpace` for arbitrary lower-semicontinuous
convex coercive functionals on real Hilbert spaces. -/
@[main_result, cite yongzhou1999 "Chapter 2, Section 5, Theorem 5.2" (relation := adapted)]
theorem exists_optimal_nonlinear_control_hilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedSpace.IsReflexive ℝ H]
    {K : Set H} (hK_ne : K.Nonempty)
    {J : H → ℝ} (hJ_conv : ConvexOn ℝ K J)
    (hJ_lsc : ∀ c : ℝ, IsClosed {u ∈ K | J u ≤ c})
    (hJ_coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ K, J u ≤ M → ‖u‖ ≤ R) :
    ∃ uStar ∈ K, ∀ u ∈ K, J uStar ≤ J u := by
  let D (c : ℝ) : Set H := {u ∈ K | J u ≤ c}
  have hc (c : ℝ) : IsClosed (D c) := hJ_lsc c
  have hb (c : ℝ) : Bornology.IsBounded (D c) := by
    obtain ⟨R, hR⟩ := hJ_coercive c
    refine (Metric.isBounded_closedBall (x := (0 : H)) (r := max R 0)).subset fun u hu ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR u hu.1 hu.2).trans (le_max_left R 0)
  have hconv_sub (c : ℝ) : Convex ℝ (D c) := hJ_conv.convex_le c
  obtain ⟨u₀, hu₀⟩ := hK_ne
  let M₀ : ℝ := J u₀ + 1
  let W (c : ℝ) : Set (WeakSpace ℝ H) := toWeakSpace ℝ H '' D c
  have hcompact : IsCompact (W M₀) := NormedSpace.IsReflexive.isCompact_toWeakSpace_image
    (hb M₀) (hc M₀) (hconv_sub M₀)
  have hWclosed (c : ℝ) : IsClosed (W c) :=
    (hconv_sub c).isClosed_toWeakSpace_image (hc c)
  have hbd : BddBelow (J '' K) := by
    by_contra hnb
    have hnonempty_neg (n : ℕ) : (D (min M₀ (-(n : ℝ)))).Nonempty := by
      have hnot_lb : ¬ ∀ y ∈ J '' K, min M₀ (-(n : ℝ)) ≤ y := fun h ↦ hnb ⟨_, h⟩
      push Not at hnot_lb
      obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := hnot_lb
      exact ⟨y, hy, hlt.le⟩
    have hfin_neg (s : Finset ℕ) : (W M₀ ∩ ⋂ n ∈ s, W (min M₀ (-(n : ℝ)))).Nonempty := by
      let N := s.sup id
      obtain ⟨y, hyK, hyJ⟩ := hnonempty_neg N
      refine ⟨toWeakSpace ℝ H y, ⟨y, ⟨hyK, hyJ.trans (min_le_left _ _)⟩, rfl⟩, ?_⟩
      simp only [Set.mem_iInter]
      refine fun n hn ↦ ⟨y, ⟨hyK, hyJ.trans ?_⟩, rfl⟩
      exact min_le_min_left M₀ (neg_le_neg (by exact_mod_cast Finset.le_sup (f := id) hn))
    obtain ⟨_, ⟨p, _, rfl⟩, hp⟩ := hcompact.inter_iInter_nonempty _ (fun n ↦ hWclosed _) hfin_neg
    have hle_neg (n : ℕ) : J p ≤ -(n : ℝ) := by
      obtain ⟨y, hy, he⟩ := Set.mem_iInter.mp hp n
      have he' : y = p := (toWeakSpace ℝ H).injective he
      exact (he' ▸ hy.2).trans (min_le_right _ _)
    obtain ⟨n, hn⟩ := exists_nat_gt (-J p)
    linarith [hle_neg n]
  let L : ℝ := sInf (J '' K)
  have hL : L ≤ J u₀ := csInf_le hbd (Set.mem_image_of_mem J hu₀)
  let C (n : ℕ) : ℝ := L + 1 / ((n : ℝ) + 1)
  have hC_le (n : ℕ) : C n ≤ M₀ := add_le_add hL ((div_le_one (by positivity)).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hC_mono (i j : ℕ) (hij : i ≤ j) : C j ≤ C i := add_le_add le_rfl
    (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hfinite (s : Finset ℕ) : (W M₀ ∩ ⋂ i ∈ s, W (C i)).Nonempty := by
    let N := s.sup id
    have hCN : L < C N := lt_add_of_pos_right L (by positivity)
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (⟨J u₀, u₀, hu₀, rfl⟩ : (J '' K).Nonempty) hCN
    refine ⟨_, ⟨y, ⟨hy, hlt.le.trans (hC_le N)⟩, rfl⟩, ?_⟩
    simp only [Set.mem_iInter]
    exact fun i hi ↦ ⟨y, ⟨hy, hlt.le.trans (hC_mono i N (Finset.le_sup (f := id) hi))⟩, rfl⟩
  obtain ⟨_, ⟨uStar, huStar, rfl⟩, hmem⟩ :=
    hcompact.inter_iInter_nonempty _ (fun n ↦ hWclosed _) hfinite
  have hle_C (n : ℕ) : J uStar ≤ C n := by
    obtain ⟨y, hy, he⟩ := Set.mem_iInter.mp hmem n
    have he' : y = uStar := (toWeakSpace ℝ H).injective he
    simpa only [he'] using hy.2
  have hle_L : J uStar ≤ L := by
    have hlim : Tendsto C atTop (𝓝 L) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [C, add_zero] using (tendsto_const_nhds (x := L)).add h0
    exact ge_of_tendsto hlim (Eventually.of_forall hle_C)
  exact ⟨uStar, huStar.1, fun u hu ↦ hle_L.trans (csInf_le hbd (Set.mem_image_of_mem J hu))⟩

private lemma lp_two_norm_sq_eq {α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : Lp E 2 ν) :
    ∫ z, ‖f z‖ ^ 2 ∂ν = ‖f‖ ^ 2 := by
  have h : inner ℝ f f = ∫ z, inner ℝ (f z) (f z) ∂ν := L2.inner_def (𝕜 := ℝ) f f
  rw [real_inner_self_eq_norm_sq] at h
  rw [h]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ (real_inner_self_eq_norm_sq (f z)).symm)

private lemma tendstoInMeasure_of_tendsto_lp {α E : Type*} [MeasurableSpace α]
    {ν : Measure α} [NormedAddCommGroup E] {seq : ℕ → Lp E 2 ν}
    {f : Lp E 2 ν} (hlim : Tendsto seq atTop (𝓝 f)) :
    TendstoInMeasure ν (fun n z ↦ seq n z) atTop (fun z ↦ f z) := by
  have hdist : Tendsto (fun n ↦ ‖seq n - f‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hlim
  intro ε hε
  by_cases htop : ε = ⊤
  · subst htop
    have hz : (fun n ↦ ν {z | ⊤ ≤ edist (seq n z) (f z)}) = fun _ ↦ 0 := by
      ext n
      have he : {z | ⊤ ≤ edist (seq n z) (f z)} = ∅ := by
        ext z; simp [edist_ne_top]
      rw [he, measure_empty]
    rw [hz]; exact tendsto_const_nhds
  · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    have hsq_tend : Tendsto (fun n ↦ ENNReal.ofReal (‖seq n - f‖ ^ 2 / ε.toReal ^ 2))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ ‖seq n - f‖ ^ 2 / ε.toReal ^ 2) atTop (𝓝 0) := by
        simpa using (hdist.pow 2).div_const (ε.toReal ^ 2)
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq_tend
      (fun _ ↦ bot_le) (fun n ↦ ?_)
    have hmeas_n : AEMeasurable (fun z ↦ ‖(seq n - f) z‖ₑ ^ (2 : ℝ)) ν :=
      ((Lp.aestronglyMeasurable (seq n - f)).enorm.pow_const 2)
    have hsub : ν {z | ε ≤ edist (seq n z) (f z)} ≤
        ν {z | ε.toReal ^ 2 ≤ ‖(seq n - f) z‖ ^ 2} := by
      refine measure_mono_ae ?_
      filter_upwards [Lp.coeFn_sub (seq n) f] with z hz hle
      rw [hz, Pi.sub_apply]
      have h1 : ε.toReal ≤ ‖seq n z - f z‖ := by
        rw [edist_eq_enorm_sub, ← ofReal_norm] at hle
        exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
          (by rwa [ENNReal.ofReal_toReal htop])
      exact pow_le_pow_left₀ hε_pos.le h1 2
    have hmarkov : ENNReal.ofReal (ε.toReal ^ 2) * ν {z | ε.toReal ^ 2 ≤ ‖(seq n - f) z‖ ^ 2} ≤
        ∫⁻ z, ENNReal.ofReal (‖(seq n - f) z‖ ^ 2) ∂ν := by
      have h1 := mul_meas_ge_le_lintegral₀
        (ENNReal.measurable_ofReal.comp_aemeasurable
          ((Lp.aestronglyMeasurable (seq n - f)).norm.pow 2).aemeasurable)
        (ENNReal.ofReal (ε.toReal ^ 2))
      refine (mul_le_mul_right (measure_mono fun z hz ↦ ENNReal.ofReal_le_ofReal hz) _).trans h1
    have hnorm_eq : ∫⁻ z, ENNReal.ofReal (‖(seq n - f) z‖ ^ 2) ∂ν =
        ENNReal.ofReal (‖seq n - f‖ ^ 2) := by
      have h := Lp.norm_def (seq n - f)
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable _)] at h
      have h' : (∫⁻ z, ENNReal.ofReal (‖(seq n - f) z‖ ^ 2) ∂ν) ^ ((1 : ℝ) / 2) =
          ENNReal.ofReal ‖seq n - f‖ := by
        rw [h, ENNReal.ofReal_toReal]
        · simp only [ENNReal.toReal_ofNat, one_div]
          congr 1; refine lintegral_congr fun z ↦ ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_two]
        · rw [← eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
            (Lp.aestronglyMeasurable _)]
          exact Lp.eLpNorm_ne_top (seq n - f)
      have hsq := congrArg (fun x : ℝ≥0∞ ↦ x ^ (2 : ℝ)) h'
      simp only [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
        ENNReal.rpow_one] at hsq
      rw [ENNReal.ofReal_pow (norm_nonneg _)]
      simpa [ENNReal.rpow_two] using hsq
    refine hsub.trans ?_
    rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hε_pos)]
    refine (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr
        (sq_pos_of_pos hε_pos)).ne') (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
    rw [mul_comm, ← hnorm_eq]
    exact hmarkov

/-- Fatou lower semicontinuity of a Bochner integral functional on `L²(ν)` for any continuous
lower-bounded integrand `φ : E → ℝ` with quadratic upper growth on a finite measure space. -/
theorem isClosed_sublevel_bochner_lp {α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] [NormedAddCommGroup E]
    {φ : E → ℝ} (hφ_cont : Continuous φ)
    {C₀ C₁ : ℝ} (hφ_lb : ∀ x, -C₀ ≤ φ x)
    (hφ_ub : ∀ x, φ x ≤ C₁ * (1 + ‖x‖ ^ 2)) :
    ∀ c : ℝ, IsClosed {f : Lp E 2 ν | ∫ z, φ (f z) ∂ν ≤ c} := by
  have hint (f : Lp E 2 ν) : Integrable (fun z ↦ φ (f z)) ν := by
    have hdom : Integrable (fun z ↦ max |C₀| |C₁| * (1 + ‖f z‖ ^ 2)) ν :=
      ((integrable_const (1 : ℝ)).add (Lp.memLp f).norm.integrable_sq).const_mul _
    refine hdom.mono' (hφ_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h1 : 0 ≤ 1 + ‖f z‖ ^ 2 := by positivity
    constructor
    · calc -(max |C₀| |C₁| * (1 + ‖f z‖ ^ 2))
          ≤ -(|C₀| * 1) := by
            have : |C₀| * 1 ≤ max |C₀| |C₁| * (1 + ‖f z‖ ^ 2) :=
              mul_le_mul (le_max_left _ _) (by linarith [sq_nonneg ‖f z‖]) (by norm_num)
                (by positivity)
            linarith
        _ ≤ -C₀ := by linarith [le_abs_self C₀]
        _ ≤ φ (f z) := hφ_lb _
    · calc φ (f z) ≤ C₁ * (1 + ‖f z‖ ^ 2) := hφ_ub _
        _ ≤ |C₁| * (1 + ‖f z‖ ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self C₁) h1
        _ ≤ max |C₀| |C₁| * (1 + ‖f z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) h1
  intro c
  refine isSeqClosed_iff_isClosed.mp fun seq f hmem hlim ↦ ?_
  have htin : TendstoInMeasure ν (fun n z ↦ seq n z) atTop (fun z ↦ f z) :=
    tendstoInMeasure_of_tendsto_lp hlim
  obtain ⟨ns, hns_mono, hns_ae⟩ := htin.exists_seq_tendsto_ae
  let ψ (x : E) : ℝ := φ x + C₀
  have hψ_nn (x : E) : 0 ≤ ψ x := by dsimp only [ψ]; linarith [hφ_lb x]
  have hψ_cont : Continuous ψ := hφ_cont.add continuous_const
  have hmass : ∫ _z : α, C₀ ∂ν = ν.real Set.univ * C₀ := by simp [smul_eq_mul]
  have hfatou : ∫⁻ z, ENNReal.ofReal (ψ (f z)) ∂ν ≤
      liminf (fun k ↦ ∫⁻ z, ENNReal.ofReal (ψ (seq (ns k) z)) ∂ν) atTop := by
    have hlim_en : ∀ᵐ z ∂ν, Tendsto (fun k ↦ ENNReal.ofReal (ψ (seq (ns k) z))) atTop
        (𝓝 (ENNReal.ofReal (ψ (f z)))) :=
      hns_ae.mono fun z hz ↦
        (ENNReal.continuous_ofReal.tendsto _).comp ((hψ_cont.tendsto _).comp hz)
    calc ∫⁻ z, ENNReal.ofReal (ψ (f z)) ∂ν
        = ∫⁻ z, liminf (fun k ↦ ENNReal.ofReal (ψ (seq (ns k) z))) atTop ∂ν :=
          lintegral_congr_ae (hlim_en.mono fun z hz ↦ hz.liminf_eq.symm)
      _ ≤ liminf (fun k ↦ ∫⁻ z, ENNReal.ofReal (ψ (seq (ns k) z)) ∂ν) atTop :=
          lintegral_liminf_le' fun k ↦ ENNReal.measurable_ofReal.comp_aemeasurable
            (hψ_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (seq (ns k)))).aemeasurable
  have hle_k (k : ℕ) : ∫⁻ z, ENNReal.ofReal (ψ (seq (ns k) z)) ∂ν ≤
      ENNReal.ofReal (c + ν.real Set.univ * C₀) := by
    have hint_ψ : Integrable (fun z ↦ ψ (seq (ns k) z)) ν :=
      (hint (seq (ns k))).add (integrable_const C₀)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ψ (Eventually.of_forall fun _ ↦ hψ_nn _)]
    refine ENNReal.ofReal_le_ofReal ?_
    change ∫ z, (φ (seq (ns k) z) + C₀) ∂ν ≤ _
    rw [integral_add (hint (seq (ns k))) (integrable_const C₀), hmass]
    have hmk : ∫ z, φ (seq (ns k) z) ∂ν ≤ c := hmem (ns k)
    linarith
  have hlim_le : liminf (fun k ↦ ∫⁻ z, ENNReal.ofReal (ψ (seq (ns k) z)) ∂ν) atTop ≤
      ENNReal.ofReal (c + ν.real Set.univ * C₀) :=
    liminf_le_of_frequently_le' (Eventually.of_forall hle_k).frequently
  have hf_ψ_int : Integrable (fun z ↦ ψ (f z)) ν := (hint f).add (integrable_const C₀)
  have hf_en : ∫⁻ z, ENNReal.ofReal (ψ (f z)) ∂ν = ENNReal.ofReal (∫ z, ψ (f z) ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hf_ψ_int (Eventually.of_forall fun _ ↦ hψ_nn _)).symm
  have hc_nn : 0 ≤ c + ν.real Set.univ * C₀ := by
    have h0 : ∫ z, ψ (seq 0 z) ∂ν = ∫ z, φ (seq 0 z) ∂ν + ν.real Set.univ * C₀ := by
      change ∫ z, (φ (seq 0 z) + C₀) ∂ν = _
      rw [integral_add (hint (seq 0)) (integrable_const C₀), hmass]
    have hnn : 0 ≤ ∫ z, ψ (seq 0 z) ∂ν := integral_nonneg fun _ ↦ hψ_nn _
    have hm0 : ∫ z, φ (seq 0 z) ∂ν ≤ c := hmem 0
    linarith
  have hreal_le : ∫ z, ψ (f z) ∂ν ≤ c + ν.real Set.univ * C₀ :=
    (ENNReal.ofReal_le_ofReal_iff hc_nn).mp (hf_en ▸ hfatou.trans hlim_le)
  change ∫ z, (φ (f z) + C₀) ∂ν ≤ _ at hreal_le
  rw [integral_add (hint f) (integrable_const C₀), hmass] at hreal_le
  change ∫ z, φ (f z) ∂ν ≤ c
  linarith

end HilbertDirectMethod

section LinearControlledMultiSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {d m p : ℕ}

/-- Truncated predictable representative of `u : PredictableMultiL2 μ ℱ T p`, equal to `0` for
`s > T`, so it is square-integrable on every finite horizon `[0, T']`. -/
noncomputable def truncateControlLp {T : ℝ≥0} (u : PredictableMultiL2 μ ℱ T p)
    (s : ℝ≥0) (ω : Ω) : MultiState p :=
  if s ≤ T then u (s, ω) else 0

omit [IsProbabilityMeasure μ] in
lemma isStronglyPredictable_truncateControlLp {T : ℝ≥0} (u : PredictableMultiL2 μ ℱ T p) :
    IsStronglyPredictable ℱ (truncateControlLp u) := by
  have hIic : MeasurableSet[ℱ.predictable] (Set.Iic T ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_predictable_Iic_prod MeasurableSet.univ
  have hind : StronglyMeasurable[ℱ.predictable]
      ((Set.Iic T ×ˢ (Set.univ : Set Ω)).indicator (fun z : ℝ≥0 × Ω ↦ u z)) :=
    (Lp.stronglyMeasurable u).indicator hIic
  have h_eq : Function.uncurry (truncateControlLp u) =
      (Set.Iic T ×ˢ (Set.univ : Set Ω)).indicator (fun z : ℝ≥0 × Ω ↦ u z) := by
    funext ⟨s, ω⟩
    by_cases h : s ≤ T <;> simp [truncateControlLp, Function.uncurry, Set.indicator, h]
  unfold IsStronglyPredictable
  rw [h_eq]; exact hind

lemma memLp_truncateControlLp {T : ℝ≥0} (u : PredictableMultiL2 μ ℱ T p) (T' : ℝ≥0) :
    MemLp (Function.uncurry (truncateControlLp u)) 2 (trimMeasureT (μ := μ) T' ℱ) := by
  have hsm : StronglyMeasurable[ℱ.predictable]
      (Function.uncurry (truncateControlLp u)) := isStronglyPredictable_truncateControlLp u
  refine (memLp_two_iff_integrable_sq_norm (α := ℝ≥0 × Ω) (m := ℱ.predictable)
    hsm.aestronglyMeasurable).mpr ?_
  have hfin : (∫⁻ z, ENNReal.ofReal (‖truncateControlLp u z.1 z.2‖ ^ 2)
      ∂(trimMeasureT (μ := μ) T' ℱ)) < ⊤ := by
    have hmeas_p : Measurable[ℱ.predictable]
        (fun z : ℝ≥0 × Ω ↦ ENNReal.ofReal (‖truncateControlLp u z.1 z.2‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hsm.norm.pow 2).measurable)
    have hmeas_u : Measurable[ℱ.predictable]
        (fun z : ℝ≥0 × Ω ↦ ENNReal.ofReal (‖u z‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((Lp.stronglyMeasurable u).norm.pow 2).measurable
    have hS : MeasurableSet (Set.Iic T ×ˢ (Set.univ : Set Ω)) :=
      measurableSet_Iic.prod MeasurableSet.univ
    rw [trimMeasureT, lintegral_trim ℱ.predictable_le_prod hmeas_p]
    have hsub : ∫⁻ z, ENNReal.ofReal (‖truncateControlLp u z.1 z.2‖ ^ 2)
          ∂((timeMeasureT T').prod μ) ≤
        ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2) ∂((timeMeasureT T).prod μ) := by
      have hind_eq : ∀ z : ℝ≥0 × Ω, ENNReal.ofReal (‖truncateControlLp u z.1 z.2‖ ^ 2) =
          (Set.Iic T ×ˢ (Set.univ : Set Ω)).indicator
            (fun z ↦ ENNReal.ofReal (‖u z‖ ^ 2)) z := fun z ↦ by
        by_cases h : z.1 ≤ T <;> simp [truncateControlLp, Set.indicator, h]
      simp_rw [hind_eq]
      rw [lintegral_indicator hS]
      have hle : ((timeMeasureT T').prod μ).restrict (Set.Iic T ×ˢ Set.univ) ≤
          (timeMeasureT T).prod μ := by
        rw [← Measure.prod_restrict]
        refine Measure.prod_mono ?_ (by simp)
        rw [timeMeasureT, timeMeasureT, Measure.restrict_restrict measurableSet_Iic]
        exact Measure.restrict_mono (fun s (hs : s ∈ Set.Iic T ∩ Set.Ioc 0 T') ↦
          show s ∈ Set.Ioc 0 T from ⟨hs.2.1, hs.1⟩) le_rfl
      exact lintegral_mono' hle le_rfl
    refine hsub.trans_lt ?_
    rw [← lintegral_trim ℱ.predictable_le_prod hmeas_u]
    have hi_u : Integrable (fun z : ℝ≥0 × Ω ↦ ‖u z‖ ^ 2) (trimMeasureT (μ := μ) T ℱ) :=
      (Lp.memLp u).norm.integrable_sq
    have hfin_u := hi_u.hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin_u
    refine lt_of_eq_of_lt (lintegral_congr fun z ↦ ?_) hfin_u
    exact (Real.enorm_eq_ofReal (sq_nonneg _)).symm
  refine ⟨(hsm.norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_eq_of_lt (lintegral_congr fun z ↦ ?_) hfin
  exact Real.enorm_eq_ofReal (sq_nonneg _)

/-- Constant-coefficient multidimensional linear controlled Wiener SDE data:
`dX_t = (A X_t + B u_t) dt + ∑_j (C j X_t + D j u_t) dW^j_t`. -/
structure LinearControlledMultiSDEData (d m p : ℕ) where
  /-- State drift matrix `A ∈ L(ℝ^d, ℝ^d)`. -/
  A : MultiState d →L[ℝ] MultiState d
  /-- Control drift matrix `B ∈ L(ℝ^p, ℝ^d)`. -/
  B : MultiState p →L[ℝ] MultiState d
  /-- State diffusion matrices `C_j ∈ L(ℝ^d, ℝ^d)`. -/
  C : Fin m → MultiState d →L[ℝ] MultiState d
  /-- Control diffusion matrices `D_j ∈ L(ℝ^p, ℝ^d)`. -/
  D : Fin m → MultiState p →L[ℝ] MultiState d

/-- For any `u : PredictableMultiL2 μ ℱ T p`, truncating `u` outside `[0, T]` gives a genuine
`NonautonomousMultiSDEData` for `dX = (A X + B u) dt + ∑_j (C_j X + D_j u) dW^j`. -/
noncomputable def LinearControlledMultiSDEData.toNonautonomous
    (L : LinearControlledMultiSDEData d m p) (T : ℝ≥0)
    (u : PredictableMultiL2 μ ℱ T p) :
    NonautonomousMultiSDEData ℱ μ d m where
  drift s ω x := L.A x + L.B (truncateControlLp u s ω)
  diff s ω x j := L.C j x + L.D j (truncateControlLp u s ω)
  driftLip := ‖L.A‖₊
  diffLip := Finset.univ.sup fun j ↦ ‖L.C j‖₊
  drift_lipschitz _ _ := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm, map_sub] using L.A.le_opNorm (x - y)
  diff_lipschitz _ _ j := LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hle : ‖L.C j‖₊ ≤ Finset.univ.sup fun k ↦ ‖L.C k‖₊ :=
      Finset.le_sup (f := fun k ↦ ‖L.C k‖₊) (Finset.mem_univ j)
    calc dist (L.C j x + L.D j _) (L.C j y + L.D j _)
        = ‖L.C j (x - y)‖ := by simp [dist_eq_norm, map_sub]
      _ ≤ ‖L.C j‖ * ‖x - y‖ := (L.C j).le_opNorm (x - y)
      _ ≤ ((Finset.univ.sup fun k ↦ ‖L.C k‖₊ : ℝ≥0) : ℝ) * dist x y := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hle) (norm_nonneg _)
  drift_predictable hX :=
    (L.A.continuous.comp_stronglyMeasurable hX).add
      (L.B.continuous.comp_stronglyMeasurable (isStronglyPredictable_truncateControlLp u))
  diff_predictable hX j :=
    ((L.C j).continuous.comp_stronglyMeasurable hX).add
      ((L.D j).continuous.comp_stronglyMeasurable (isStronglyPredictable_truncateControlLp u))
  drift_zero_memLp T' := by
    simp only [map_zero, zero_add]
    exact ((memLp_truncateControlLp u T').norm.const_mul ‖L.B‖).mono'
      (L.B.continuous.comp_stronglyMeasurable
        (isStronglyPredictable_truncateControlLp u)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ L.B.le_opNorm (truncateControlLp u z.1 z.2))
  diff_zero_memLp T' j := by
    simp only [map_zero, zero_add]
    exact ((memLp_truncateControlLp u T').norm.const_mul ‖L.D j‖).mono'
      ((L.D j).continuous.comp_stronglyMeasurable
        (isStronglyPredictable_truncateControlLp u)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ (L.D j).le_opNorm (truncateControlLp u z.1 z.2))

/-- **16.06 Existence of optimal nonlinear Bolza controls directly coupled to multidimensional
controlled Wiener SDEs.**
Let `S : PredictableMultiL2 μ ℱ T p →L[ℝ] PredictableMultiL2 μ ℱ T d` and
`S_T : PredictableMultiL2 μ ℱ T p →L[ℝ] Lp (MultiState d) 2 μ` be the bounded linear
control-to-state and control-to-terminal operators of a controlled multidimensional SDE with free
responses `X_free ∈ PredictableMultiL2 μ ℱ T d` and `Y_free ∈ Lp (MultiState d) 2 μ`. For any
nonempty closed convex constraint set `K ⊆ PredictableMultiL2 μ ℱ T p`, any continuous convex
nonlinear running cost `ℓ : MultiState d → MultiState p → ℝ` satisfying
`c ‖u‖² - C₀ ≤ ℓ x u ≤ C_u (1 + ‖x‖² + ‖u‖²)` (`c > 0`), and any continuous convex terminal cost
`g : MultiState d → ℝ` satisfying `-C₁ ≤ g y ≤ C_g (1 + ‖y‖²)`, the actual Bochner-integral Bolza
objective attains its exact global minimum on `K`.

This differs from Chapter 2, Theorem 5.2 of [yongzhou1999] by combining Fatou lower semicontinuity
with weak compactness in `toWeakSpace` directly on `PredictableMultiL2 μ ℱ T p`. -/
@[main_result, cite yongzhou1999 "Chapter 2, Section 5, Theorem 5.2" (relation := adapted)]
theorem exists_optimal_nonlinear_sde_bolza_control (T : ℝ≥0)
    {K : Set (PredictableMultiL2 μ ℱ T p)}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (X_free : PredictableMultiL2 μ ℱ T d)
    (S : PredictableMultiL2 μ ℱ T p →L[ℝ] PredictableMultiL2 μ ℱ T d)
    (Y_free : Lp (MultiState d) 2 μ)
    (S_T : PredictableMultiL2 μ ℱ T p →L[ℝ] Lp (MultiState d) 2 μ)
    {ℓ : MultiState d → MultiState p → ℝ} {g : MultiState d → ℝ}
    (hℓ_conv : ConvexOn ℝ Set.univ (fun q : MultiState d × MultiState p ↦ ℓ q.1 q.2))
    (hℓ_cont : Continuous (fun q : MultiState d × MultiState p ↦ ℓ q.1 q.2))
    (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_cont : Continuous g)
    {c C₀ C₁ C_u C_g : ℝ} (hc : 0 < c)
    (hℓ_lb : ∀ x u, c * ‖u‖ ^ 2 - C₀ ≤ ℓ x u)
    (hℓ_ub : ∀ x u, ℓ x u ≤ C_u * (1 + ‖x‖ ^ 2 + ‖u‖ ^ 2))
    (hg_lb : ∀ y, -C₁ ≤ g y)
    (hg_ub : ∀ y, g y ≤ C_g * (1 + ‖y‖ ^ 2)) :
    let J (u : PredictableMultiL2 μ ℱ T p) : ℝ :=
      (∫ z, ℓ ((X_free + S u) z) (u z) ∂(trimMeasureT (μ := μ) T ℱ)) +
        ∫ ω, g ((Y_free + S_T u) ω) ∂μ
    ∃ uStar ∈ K, ∀ u ∈ K, J uStar ≤ J u := by
  intro J
  let ν := trimMeasureT (μ := μ) T ℱ
  have hℓ_lb_const (x : MultiState d) (u : MultiState p) : -C₀ ≤ ℓ x u :=
    (by nlinarith [sq_nonneg ‖u‖] : -C₀ ≤ c * ‖u‖ ^ 2 - C₀).trans (hℓ_lb x u)
  have h_run_int (u : PredictableMultiL2 μ ℱ T p) :
      Integrable (fun z ↦ ℓ ((X_free + S u) z) (u z)) ν := by
    have hdom : Integrable (fun z ↦ max |C₀| |C_u| *
        (1 + ‖(X_free + S u) z‖ ^ 2 + ‖u z‖ ^ 2)) ν :=
      (((integrable_const (1 : ℝ)).add (Lp.memLp (X_free + S u)).norm.integrable_sq).add
        (Lp.memLp u).norm.integrable_sq).const_mul _
    refine hdom.mono'
      (hℓ_cont.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (X_free + S u)).prodMk (Lp.aestronglyMeasurable u)))
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hpos : 0 ≤ 1 + ‖(X_free + S u) z‖ ^ 2 + ‖u z‖ ^ 2 := by positivity
    constructor
    · have : |C₀| * 1 ≤ max |C₀| |C_u| * (1 + ‖(X_free + S u) z‖ ^ 2 + ‖u z‖ ^ 2) :=
        mul_le_mul (le_max_left _ _) (by nlinarith [sq_nonneg ‖(X_free + S u) z‖, sq_nonneg ‖u z‖])
          (by norm_num) (by positivity)
      linarith [le_abs_self C₀, hℓ_lb_const ((X_free + S u) z) (u z)]
    · calc ℓ ((X_free + S u) z) (u z)
          ≤ C_u * (1 + ‖(X_free + S u) z‖ ^ 2 + ‖u z‖ ^ 2) := hℓ_ub _ _
        _ ≤ |C_u| * (1 + ‖(X_free + S u) z‖ ^ 2 + ‖u z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (le_abs_self C_u) hpos
        _ ≤ max |C₀| |C_u| * (1 + ‖(X_free + S u) z‖ ^ 2 + ‖u z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hpos
  have h_term_int (u : PredictableMultiL2 μ ℱ T p) :
      Integrable (fun ω ↦ g ((Y_free + S_T u) ω)) μ := by
    have hdom : Integrable (fun ω ↦ max |C₁| |C_g| * (1 + ‖(Y_free + S_T u) ω‖ ^ 2)) μ :=
      ((integrable_const (1 : ℝ)).add (Lp.memLp (Y_free + S_T u)).norm.integrable_sq).const_mul _
    refine hdom.mono' (hg_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (Y_free + S_T u)))
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hpos : 0 ≤ 1 + ‖(Y_free + S_T u) ω‖ ^ 2 := by positivity
    constructor
    · have : |C₁| * 1 ≤ max |C₁| |C_g| * (1 + ‖(Y_free + S_T u) ω‖ ^ 2) :=
        mul_le_mul (le_max_left _ _) (by nlinarith [sq_nonneg ‖(Y_free + S_T u) ω‖])
          (by norm_num) (by positivity)
      linarith [le_abs_self C₁, hg_lb ((Y_free + S_T u) ω)]
    · calc g ((Y_free + S_T u) ω)
          ≤ C_g * (1 + ‖(Y_free + S_T u) ω‖ ^ 2) := hg_ub _
        _ ≤ |C_g| * (1 + ‖(Y_free + S_T u) ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (le_abs_self C_g) hpos
        _ ≤ max |C₁| |C_g| * (1 + ‖(Y_free + S_T u) ω‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hpos
  -- Convexity on `K`
  have hJ_conv : ConvexOn ℝ K J := by
    refine ⟨hK_conv, fun u hu v hv a b ha hb hab ↦ ?_⟩
    have hrun_ae : ∀ᵐ z ∂ν, ℓ ((X_free + S (a • u + b • v)) z) ((a • u + b • v) z) ≤
        a * ℓ ((X_free + S u) z) (u z) + b * ℓ ((X_free + S v) z) (v z) := by
      have hlin : X_free + S (a • u + b • v) = a • (X_free + S u) + b • (X_free + S v) := by
        rw [map_add, map_smul, map_smul, smul_add, smul_add]
        have hx : a • X_free + b • X_free = X_free := by rw [← add_smul, hab, one_smul]
        calc X_free + (a • S u + b • S v)
            = (a • X_free + b • X_free) + (a • S u + b • S v) := by rw [hx]
          _ = (a • X_free + a • S u) + (b • X_free + b • S v) := by abel
      rw [hlin]
      filter_upwards [Lp.coeFn_add (a • (X_free + S u)) (b • (X_free + S v)),
        Lp.coeFn_smul a (X_free + S u), Lp.coeFn_smul b (X_free + S v),
        Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v]
        with z h1 h2 h3 h4 h5 h6
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply,
        h4, Pi.add_apply, h5, h6, Pi.smul_apply, Pi.smul_apply]
      exact hℓ_conv.2 (Set.mem_univ ((X_free + S u) z, u z))
        (Set.mem_univ ((X_free + S v) z, v z)) ha hb hab
    have hterm_ae : ∀ᵐ ω ∂μ, g ((Y_free + S_T (a • u + b • v)) ω) ≤
        a * g ((Y_free + S_T u) ω) + b * g ((Y_free + S_T v) ω) := by
      have hlin : Y_free + S_T (a • u + b • v) = a • (Y_free + S_T u) + b • (Y_free + S_T v) := by
        rw [map_add, map_smul, map_smul, smul_add, smul_add]
        have hy : a • Y_free + b • Y_free = Y_free := by rw [← add_smul, hab, one_smul]
        calc Y_free + (a • S_T u + b • S_T v)
            = (a • Y_free + b • Y_free) + (a • S_T u + b • S_T v) := by rw [hy]
          _ = (a • Y_free + a • S_T u) + (b • Y_free + b • S_T v) := by abel
      rw [hlin]
      filter_upwards [Lp.coeFn_add (a • (Y_free + S_T u)) (b • (Y_free + S_T v)),
        Lp.coeFn_smul a (Y_free + S_T u), Lp.coeFn_smul b (Y_free + S_T v)] with ω h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply]
      exact hg_conv.2 (Set.mem_univ ((Y_free + S_T u) ω))
        (Set.mem_univ ((Y_free + S_T v) ω)) ha hb hab
    have hi1 : ∫ z, ℓ ((X_free + S (a • u + b • v)) z) ((a • u + b • v) z) ∂ν ≤
        a * ∫ z, ℓ ((X_free + S u) z) (u z) ∂ν + b * ∫ z, ℓ ((X_free + S v) z) (v z) ∂ν := by
      have h := integral_mono_ae (h_run_int _)
        (((h_run_int u).const_mul a).add ((h_run_int v).const_mul b)) hrun_ae
      have hrhs : ∫ z, (a * ℓ ((X_free + S u) z) (u z) + b * ℓ ((X_free + S v) z) (v z)) ∂ν =
          a * ∫ z, ℓ ((X_free + S u) z) (u z) ∂ν + b * ∫ z, ℓ ((X_free + S v) z) (v z) ∂ν := by
        rw [integral_add (f := fun z ↦ a * ℓ ((X_free + S u) z) (u z))
          (g := fun z ↦ b * ℓ ((X_free + S v) z) (v z))
          ((h_run_int u).const_mul a) ((h_run_int v).const_mul b),
          integral_const_mul, integral_const_mul]
      exact h.trans_eq hrhs
    have hi2 : ∫ ω, g ((Y_free + S_T (a • u + b • v)) ω) ∂μ ≤
        a * ∫ ω, g ((Y_free + S_T u) ω) ∂μ + b * ∫ ω, g ((Y_free + S_T v) ω) ∂μ := by
      have h := integral_mono_ae (h_term_int _)
        (((h_term_int u).const_mul a).add ((h_term_int v).const_mul b)) hterm_ae
      have hrhs : ∫ ω, (a * g ((Y_free + S_T u) ω) + b * g ((Y_free + S_T v) ω)) ∂μ =
          a * ∫ ω, g ((Y_free + S_T u) ω) ∂μ + b * ∫ ω, g ((Y_free + S_T v) ω) ∂μ := by
        rw [integral_add (f := fun ω ↦ a * g ((Y_free + S_T u) ω))
          (g := fun ω ↦ b * g ((Y_free + S_T v) ω))
          ((h_term_int u).const_mul a) ((h_term_int v).const_mul b),
          integral_const_mul, integral_const_mul]
      exact h.trans_eq hrhs
    change ∫ z, _ ∂ν + ∫ ω, _ ∂μ ≤ a * (∫ z, _ ∂ν + ∫ ω, _ ∂μ) + b * (∫ z, _ ∂ν + ∫ ω, _ ∂μ)
    linarith
  -- Lower semicontinuity via Fatou on product measure `ν` and terminal measure `μ`
  have hJ_lsc : ∀ M : ℝ, IsClosed {u ∈ K | J u ≤ M} := fun M ↦ by
    refine isSeqClosed_iff_isClosed.mp fun seq u hmem hlim ↦ ?_
    refine ⟨hK_closed.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ (hmem n).1), ?_⟩
    have hlim_X : Tendsto (fun n ↦ X_free + S (seq n)) atTop (𝓝 (X_free + S u)) :=
      tendsto_const_nhds.add ((S.continuous.tendsto u).comp hlim)
    have hlim_Y : Tendsto (fun n ↦ Y_free + S_T (seq n)) atTop (𝓝 (Y_free + S_T u)) :=
      tendsto_const_nhds.add ((S_T.continuous.tendsto u).comp hlim)
    have htin_u := by
      letI : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact tendstoInMeasure_of_tendsto_lp (ν := ν) hlim
    have htin_X := by
      letI : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact tendstoInMeasure_of_tendsto_lp (ν := ν) hlim_X
    have htin_Y : TendstoInMeasure μ (fun n ω ↦ (Y_free + S_T (seq n)) ω) atTop
        (fun ω ↦ (Y_free + S_T u) ω) :=
      tendstoInMeasure_of_tendsto_lp hlim_Y
    -- Extract a single common subsequence converging a.e. for `u`, `X`, and `Y`!
    obtain ⟨ns₁, hns₁_mono, hns₁_u⟩ := htin_u.exists_seq_tendsto_ae
    have htin_X1 : TendstoInMeasure ν (fun k z ↦ (X_free + S (seq (ns₁ k))) z) atTop
        (fun z ↦ (X_free + S u) z) := fun ε hε ↦ (htin_X ε hε).comp hns₁_mono.tendsto_atTop
    obtain ⟨ns₂, hns₂_mono, hns₂_X⟩ := htin_X1.exists_seq_tendsto_ae
    have htin_Y2 : TendstoInMeasure μ (fun k ω ↦ (Y_free + S_T (seq (ns₁ (ns₂ k)))) ω) atTop
        (fun ω ↦ (Y_free + S_T u) ω) :=
      fun ε hε ↦ (htin_Y ε hε).comp (hns₁_mono.comp hns₂_mono).tendsto_atTop
    obtain ⟨ns₃, hns₃_mono, hns₃_Y⟩ := htin_Y2.exists_seq_tendsto_ae
    let ns := ns₁ ∘ ns₂ ∘ ns₃
    have h_ae_u : ∀ᵐ z ∂ν, Tendsto (fun k ↦ seq (ns k) z) atTop (𝓝 (u z)) :=
      hns₁_u.mono fun z hz ↦ hz.comp (hns₂_mono.comp hns₃_mono).tendsto_atTop
    have h_ae_X : ∀ᵐ z ∂ν, Tendsto (fun k ↦ (X_free + S (seq (ns k))) z) atTop
        (𝓝 ((X_free + S u) z)) :=
      hns₂_X.mono fun z hz ↦ hz.comp hns₃_mono.tendsto_atTop
    let ψ₁ (x : MultiState d) (v : MultiState p) : ℝ := ℓ x v + C₀
    let ψ₂ (y : MultiState d) : ℝ := g y + C₁
    have hψ₁_nn (x : MultiState d) (v : MultiState p) : 0 ≤ ψ₁ x v := by
      dsimp only [ψ₁]; linarith [hℓ_lb_const x v]
    have hψ₂_nn (y : MultiState d) : 0 ≤ ψ₂ y := by dsimp only [ψ₂]; linarith [hg_lb y]
    have hf₁ : ∫⁻ z, ENNReal.ofReal (ψ₁ ((X_free + S u) z) (u z)) ∂ν ≤
        liminf (fun k ↦ ∫⁻ z, ENNReal.ofReal (ψ₁ ((X_free + S (seq (ns k))) z) (seq (ns k) z)) ∂ν)
          atTop := by
      have hlim_en : ∀ᵐ z ∂ν,
          Tendsto (fun k ↦ ENNReal.ofReal (ψ₁ ((X_free + S (seq (ns k))) z) (seq (ns k) z))) atTop
            (𝓝 (ENNReal.ofReal (ψ₁ ((X_free + S u) z) (u z)))) := by
        filter_upwards [h_ae_X, h_ae_u] with z hX hu
        exact (ENNReal.continuous_ofReal.tendsto _).comp
          (((hℓ_cont.add continuous_const).tendsto _).comp (hX.prodMk_nhds hu))
      calc ∫⁻ z, ENNReal.ofReal (ψ₁ ((X_free + S u) z) (u z)) ∂ν
          = ∫⁻ z, liminf (fun k ↦ ENNReal.ofReal (ψ₁ ((X_free + S (seq (ns k))) z)
              (seq (ns k) z))) atTop ∂ν :=
            lintegral_congr_ae (hlim_en.mono fun z hz ↦ hz.liminf_eq.symm)
        _ ≤ liminf (fun k ↦ ∫⁻ z, ENNReal.ofReal (ψ₁ ((X_free + S (seq (ns k))) z)
              (seq (ns k) z)) ∂ν) atTop :=
            lintegral_liminf_le' fun k ↦ ENNReal.measurable_ofReal.comp_aemeasurable
              (((hℓ_cont.add continuous_const).comp_aestronglyMeasurable
                ((Lp.aestronglyMeasurable _).prodMk (Lp.aestronglyMeasurable _))).aemeasurable)
    have hf₂ : ∫⁻ ω, ENNReal.ofReal (ψ₂ ((Y_free + S_T u) ω)) ∂μ ≤
        liminf (fun k ↦ ∫⁻ ω, ENNReal.ofReal (ψ₂ ((Y_free + S_T (seq (ns k))) ω)) ∂μ) atTop := by
      have hlim_en : ∀ᵐ ω ∂μ,
          Tendsto (fun k ↦ ENNReal.ofReal (ψ₂ ((Y_free + S_T (seq (ns k))) ω))) atTop
            (𝓝 (ENNReal.ofReal (ψ₂ ((Y_free + S_T u) ω)))) :=
        hns₃_Y.mono fun ω hω ↦
          (ENNReal.continuous_ofReal.tendsto _).comp
            (((hg_cont.add continuous_const).tendsto _).comp hω)
      calc ∫⁻ ω, ENNReal.ofReal (ψ₂ ((Y_free + S_T u) ω)) ∂μ
          = ∫⁻ ω, liminf (fun k ↦ ENNReal.ofReal (ψ₂ ((Y_free + S_T (seq (ns k))) ω))) atTop ∂μ :=
            lintegral_congr_ae (hlim_en.mono fun ω hω ↦ hω.liminf_eq.symm)
        _ ≤ liminf (fun k ↦ ∫⁻ ω, ENNReal.ofReal (ψ₂ ((Y_free + S_T (seq (ns k))) ω)) ∂μ) atTop :=
            lintegral_liminf_le' fun k ↦ ENNReal.measurable_ofReal.comp_aemeasurable
              (((hg_cont.add continuous_const).comp_aestronglyMeasurable
                (Lp.aestronglyMeasurable _)).aemeasurable)
    have hsum_le : ENNReal.ofReal ((∫ z, ψ₁ ((X_free + S u) z) (u z) ∂ν) +
        ∫ ω, ψ₂ ((Y_free + S_T u) ω) ∂μ) ≤
        ENNReal.ofReal (M + ν.real Set.univ * C₀ + C₁) := by
      have heq_l : ENNReal.ofReal ((∫ z, ψ₁ ((X_free + S u) z) (u z) ∂ν) +
          ∫ ω, ψ₂ ((Y_free + S_T u) ω) ∂μ) =
          (∫⁻ z, ENNReal.ofReal (ψ₁ ((X_free + S u) z) (u z)) ∂ν) +
            ∫⁻ ω, ENNReal.ofReal (ψ₂ ((Y_free + S_T u) ω)) ∂μ := by
        rw [ENNReal.ofReal_add (integral_nonneg fun _ ↦ hψ₁_nn _ _)
            (integral_nonneg fun _ ↦ hψ₂_nn _)]
        have h1 : ENNReal.ofReal (∫ z, ψ₁ ((X_free + S u) z) (u z) ∂ν) =
            ∫⁻ z, ENNReal.ofReal (ψ₁ ((X_free + S u) z) (u z)) ∂ν :=
          ofReal_integral_eq_lintegral_ofReal ((h_run_int u).add (integrable_const C₀))
            (Eventually.of_forall fun _ ↦ hψ₁_nn _ _)
        have h2 : ENNReal.ofReal (∫ ω, ψ₂ ((Y_free + S_T u) ω) ∂μ) =
            ∫⁻ ω, ENNReal.ofReal (ψ₂ ((Y_free + S_T u) ω)) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal ((h_term_int u).add (integrable_const C₁))
            (Eventually.of_forall fun _ ↦ hψ₂_nn _ )
        rw [h1, h2]
      rw [heq_l]
      let a (k : ℕ) : ℝ≥0∞ :=
        ∫⁻ z, ENNReal.ofReal (ψ₁ ((X_free + S (seq (ns k))) z) (seq (ns k) z)) ∂ν
      let b (k : ℕ) : ℝ≥0∞ :=
        ∫⁻ ω, ENNReal.ofReal (ψ₂ ((Y_free + S_T (seq (ns k))) ω)) ∂μ
      let C : ℝ≥0∞ := ENNReal.ofReal (M + ν.real Set.univ * C₀ + C₁)
      have hterm_k (k : ℕ) : a k + b k ≤ C := by
        have h1 : a k = ENNReal.ofReal (∫ z, ψ₁ ((X_free + S (seq (ns k))) z) (seq (ns k) z) ∂ν) :=
          (ofReal_integral_eq_lintegral_ofReal ((h_run_int (seq (ns k))).add (integrable_const C₀))
            (Eventually.of_forall fun _ ↦ hψ₁_nn _ _)).symm
        have h2 : b k = ENNReal.ofReal (∫ ω, ψ₂ ((Y_free + S_T (seq (ns k))) ω) ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal ((h_term_int (seq (ns k))).add (integrable_const C₁))
            (Eventually.of_forall fun _ ↦ hψ₂_nn _ )).symm
        rw [h1, h2, ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ hψ₁_nn _ _)
          (integral_nonneg fun _ ↦ hψ₂_nn _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hm0 : ∫ _z : ℝ≥0 × Ω, C₀ ∂ν = ν.real Set.univ * C₀ := by simp [smul_eq_mul]
        have hm1 : ∫ _ω : Ω, C₁ ∂μ = C₁ := by simp
        change ∫ z, (ℓ _ _ + C₀) ∂ν + ∫ ω, (g _ + C₁) ∂μ ≤ _
        rw [integral_add (h_run_int _) (integrable_const C₀),
          integral_add (h_term_int _) (integrable_const C₁), hm0, hm1]
        linarith [(hmem (ns k)).2]
      have hsuper : liminf a atTop + liminf b atTop ≤ C := by
        have hlb_le_C : liminf b atTop ≤ C :=
          liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦
            le_add_self.trans (hterm_k k)).frequently
        have hla_le_C : liminf a atTop ≤ C :=
          liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦
            le_self_add.trans (hterm_k k)).frequently
        have hstep : liminf b atTop ≤ C - liminf a atTop := by
          refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
          have hb_ev : ∀ᶠ k in atTop, r ≤ b k :=
            (eventually_lt_of_lt_liminf hr).mono fun _ h ↦ h.le
          have ha_ev : ∀ᶠ k in atTop, a k ≤ C - r :=
            hb_ev.mono fun k hk ↦
              ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
                (hk.trans (le_add_self.trans (hterm_k k))))
                ((add_le_add_right hk (a k)).trans (hterm_k k))
          have h1 : liminf a atTop ≤ C - r := liminf_le_of_frequently_le' ha_ev.frequently
          have h2 : liminf a atTop + r ≤ C :=
            add_le_of_le_tsub_right_of_le (hr.le.trans hlb_le_C) h1
          exact ENNReal.le_sub_of_add_le_left
            (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hla_le_C) h2
        exact add_le_of_le_tsub_left_of_le hla_le_C hstep
      exact (add_le_add hf₁ hf₂).trans hsuper
    have hM_nn : 0 ≤ M + ν.real Set.univ * C₀ + C₁ := by
      have hm0 : ∫ _z : ℝ≥0 × Ω, C₀ ∂ν = ν.real Set.univ * C₀ := by simp [smul_eq_mul]
      have hm1 : ∫ _ω : Ω, C₁ ∂μ = C₁ := by simp
      have h1 : 0 ≤ ∫ z, ψ₁ ((X_free + S (seq 0)) z) (seq 0 z) ∂ν :=
        integral_nonneg fun _ ↦ hψ₁_nn _ _
      have h2 : 0 ≤ ∫ ω, ψ₂ ((Y_free + S_T (seq 0)) ω) ∂μ :=
        integral_nonneg fun _ ↦ hψ₂_nn _
      change 0 ≤ ∫ z, (ℓ _ _ + C₀) ∂ν at h1
      change 0 ≤ ∫ ω, (g _ + C₁) ∂μ at h2
      rw [integral_add (h_run_int _) (integrable_const C₀), hm0] at h1
      rw [integral_add (h_term_int _) (integrable_const C₁), hm1] at h2
      linarith [(hmem 0).2]
    have hreal := (ENNReal.ofReal_le_ofReal_iff hM_nn).mp hsum_le
    change ∫ z, (ℓ _ _ + C₀) ∂ν + ∫ ω, (g _ + C₁) ∂μ ≤ _ at hreal
    rw [integral_add (h_run_int u) (integrable_const C₀),
      integral_add (h_term_int u) (integrable_const C₁)] at hreal
    have hm0 : ∫ _z : ℝ≥0 × Ω, C₀ ∂ν = ν.real Set.univ * C₀ := by simp [smul_eq_mul]
    have hm1 : ∫ _ω : Ω, C₁ ∂μ = C₁ := by simp
    rw [hm0, hm1] at hreal
    change ∫ z, _ ∂ν + ∫ ω, _ ∂μ ≤ M
    linarith
  -- Coercivity on `K`
  have hJ_coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ K, J u ≤ M → ‖u‖ ≤ R := fun M ↦ by
    refine ⟨Real.sqrt (max 0 ((M + ν.real Set.univ * C₀ + C₁) / c)), fun u _ hu ↦ ?_⟩
    have h1 : c * ‖u‖ ^ 2 - ν.real Set.univ * C₀ ≤ ∫ z, ℓ ((X_free + S u) z) (u z) ∂ν := by
      have hm := integral_mono (((Lp.memLp u).norm.integrable_sq.const_mul c).sub
        (integrable_const C₀)) (h_run_int u) fun z ↦ hℓ_lb _ _
      change ∫ z, (c * ‖u z‖ ^ 2 - C₀) ∂ν ≤ _ at hm
      rw [integral_sub ((Lp.memLp u).norm.integrable_sq.const_mul c) (integrable_const C₀),
        integral_const_mul, @lp_two_norm_sq_eq (ℝ≥0 × Ω) (MultiState p) ℱ.predictable ν _ _ u] at hm
      have hm0 : ∫ _z : ℝ≥0 × Ω, C₀ ∂ν = ν.real Set.univ * C₀ := by simp [smul_eq_mul]
      linarith
    have h2 : -C₁ ≤ ∫ ω, g ((Y_free + S_T u) ω) ∂μ := by
      have hm := integral_mono (integrable_const (-C₁)) (h_term_int u) fun ω ↦ hg_lb _
      simpa using hm
    have hsq : ‖u‖ ^ 2 ≤ (M + ν.real Set.univ * C₀ + C₁) / c := by rw [le_div_iff₀ hc]; linarith
    exact (Real.le_sqrt (norm_nonneg u) (le_max_left _ _)).mpr (hsq.trans (le_max_right _ _))
  exact exists_optimal_nonlinear_control_hilbert hK_ne hJ_conv hJ_lsc hJ_coercive

end LinearControlledMultiSDE

section DiscountedInfiniteHorizon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d p : ℕ}

/-- Exponentially discounted time measure `e^{-ρ t} dt` on `ℝ≥0` (`ρ > 0`), with total mass
`1 / ρ`. -/
noncomputable def expTimeMeasure (ρ : ℝ) : Measure ℝ≥0 :=
  timeMeasure.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-ρ * (t : ℝ)))

/-- For any discount rate `ρ > 0`, `expTimeMeasure ρ` is a finite measure on `ℝ≥0` of exact total
mass `1 / ρ`. -/
theorem expTimeMeasure_univ {ρ : ℝ} (hρ : 0 < ρ) :
    expTimeMeasure ρ Set.univ = ENNReal.ofReal (1 / ρ) := by
  rw [expTimeMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) timeMeasure =
      volume.restrict (Set.range ((↑) : ℝ≥0 → ℝ)) := by
    rw [timeMeasure, hemb.map_comap]
  have hrange : Set.range ((↑) : ℝ≥0 → ℝ) = Set.Ici (0 : ℝ) := by
    ext x; simp only [Set.mem_range, Set.mem_Ici]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.coe_nonneg, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  calc ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-ρ * (t : ℝ))) ∂timeMeasure
      = ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-ρ * x)) ∂(Measure.map ((↑) : ℝ≥0 → ℝ) timeMeasure) :=
        (hemb.lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-ρ * x)))).symm
    _ = ∫⁻ x in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-ρ * x)) := by rw [hmap, hrange]
    _ = ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ρ * x)) :=
        setLIntegral_congr Ioi_ae_eq_Ici.symm
    _ = ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), Real.exp (-ρ * x)) :=
        (ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) 0)
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
    _ = ENNReal.ofReal (1 / ρ) := by
        rw [integral_exp_mul_Ioi (by linarith) 0]
        congr 1; simp

lemma isFiniteMeasure_expTimeMeasure {ρ : ℝ} (hρ : 0 < ρ) :
    IsFiniteMeasure (expTimeMeasure ρ) :=
  ⟨by rw [expTimeMeasure_univ hρ]; exact ENNReal.ofReal_lt_top⟩

/-- Discounted infinite-horizon Hilbert space `L²_ρ(ℝ≥0 × Ω; MultiState q)` equipped with the
exponentially weighted product measure `(expTimeMeasure ρ).prod μ`. -/
noncomputable abbrev DiscountedL2 (ρ : ℝ) (μ : Measure Ω) (q : ℕ) :=
  Lp (MultiState q) 2 ((expTimeMeasure ρ).prod μ)

/-- **16.06 Discounted infinite-horizon nonlinear stochastic optimal control existence.**
For any discount rate `ρ > 0`, any nonempty closed convex constraint set `K` in the exponentially
weighted Hilbert space `DiscountedL2 ρ μ p`, any continuous linear control-to-state map
`S : DiscountedL2 ρ μ p →L[ℝ] DiscountedL2 ρ μ d`, any free state `x_free`, and any continuous
convex nonlinear running cost `ℓ : MultiState d → MultiState p → ℝ` satisfying
`c ‖u‖² - C₀ ≤ ℓ x u ≤ C_u (1 + ‖x‖² + ‖u‖²)` (`c > 0`), the actual `e^{-ρt}`-discounted
infinite-horizon Bochner integral
`J_ρ(u) = ∫ z, ℓ ((x_free + S u) z) (u z) ∂((expTimeMeasure ρ).prod μ)`
attains its exact global minimum on `K`.

This differs from Chapter 2, Theorem 5.2 of [yongzhou1999] by formalizing the discounted
infinite-horizon problem directly on the exponentially weighted Hilbert space `L²_ρ` of total
time mass `1 / ρ`. -/
@[main_result, cite yongzhou1999 "Chapter 2, Section 5, Theorem 5.2" (relation := adapted)]
theorem exists_optimal_discounted_infinite_horizon_control
    {ρ : ℝ} (hρ : 0 < ρ)
    {K : Set (DiscountedL2 ρ μ p)}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (x_free : DiscountedL2 ρ μ d)
    (S : DiscountedL2 ρ μ p →L[ℝ] DiscountedL2 ρ μ d)
    {ℓ : MultiState d → MultiState p → ℝ}
    (hℓ_conv : ConvexOn ℝ Set.univ (fun q : MultiState d × MultiState p ↦ ℓ q.1 q.2))
    (hℓ_cont : Continuous (fun q : MultiState d × MultiState p ↦ ℓ q.1 q.2))
    {c C₀ C_u : ℝ} (hc : 0 < c)
    (hℓ_lb : ∀ x u, c * ‖u‖ ^ 2 - C₀ ≤ ℓ x u)
    (hℓ_ub : ∀ x u, ℓ x u ≤ C_u * (1 + ‖x‖ ^ 2 + ‖u‖ ^ 2)) :
    let ν_ρ := (expTimeMeasure ρ).prod μ
    let J (u : DiscountedL2 ρ μ p) : ℝ := ∫ z, ℓ ((x_free + S u) z) (u z) ∂ν_ρ
    ∃ uStar ∈ K, ∀ u ∈ K, J uStar ≤ J u := by
  intro ν_ρ J
  have : IsFiniteMeasure (expTimeMeasure ρ) := isFiniteMeasure_expTimeMeasure hρ
  have hmass_ρ : ν_ρ.real Set.univ = 1 / ρ := by
    rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, expTimeMeasure_univ hρ,
      measure_univ (μ := μ), mul_one, ENNReal.toReal_ofReal (by positivity)]
  have hℓ_lb_const (x : MultiState d) (u : MultiState p) : -C₀ ≤ ℓ x u :=
    (by nlinarith [sq_nonneg ‖u‖] : -C₀ ≤ c * ‖u‖ ^ 2 - C₀).trans (hℓ_lb x u)
  have h_run_int (u : DiscountedL2 ρ μ p) :
      Integrable (fun z ↦ ℓ ((x_free + S u) z) (u z)) ν_ρ := by
    have hdom : Integrable (fun z ↦ max |C₀| |C_u| *
        (1 + ‖(x_free + S u) z‖ ^ 2 + ‖u z‖ ^ 2)) ν_ρ :=
      (((integrable_const (1 : ℝ)).add (Lp.memLp (x_free + S u)).norm.integrable_sq).add
        (Lp.memLp u).norm.integrable_sq).const_mul _
    refine hdom.mono'
      (hℓ_cont.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (x_free + S u)).prodMk (Lp.aestronglyMeasurable u)))
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hpos : 0 ≤ 1 + ‖(x_free + S u) z‖ ^ 2 + ‖u z‖ ^ 2 := by positivity
    constructor
    · have : |C₀| * 1 ≤ max |C₀| |C_u| * (1 + ‖(x_free + S u) z‖ ^ 2 + ‖u z‖ ^ 2) :=
        mul_le_mul (le_max_left _ _) (by nlinarith [sq_nonneg ‖(x_free + S u) z‖, sq_nonneg ‖u z‖])
          (by norm_num) (by positivity)
      linarith [le_abs_self C₀, hℓ_lb_const ((x_free + S u) z) (u z)]
    · calc ℓ ((x_free + S u) z) (u z)
          ≤ C_u * (1 + ‖(x_free + S u) z‖ ^ 2 + ‖u z‖ ^ 2) := hℓ_ub _ _
        _ ≤ |C_u| * (1 + ‖(x_free + S u) z‖ ^ 2 + ‖u z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (le_abs_self C_u) hpos
        _ ≤ max |C₀| |C_u| * (1 + ‖(x_free + S u) z‖ ^ 2 + ‖u z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hpos
  have hJ_conv : ConvexOn ℝ K J := by
    refine ⟨hK_conv, fun u hu v hv a b ha hb hab ↦ ?_⟩
    have hlin : x_free + S (a • u + b • v) = a • (x_free + S u) + b • (x_free + S v) := by
      rw [map_add, map_smul, map_smul, smul_add, smul_add]
      have hx : a • x_free + b • x_free = x_free := by rw [← add_smul, hab, one_smul]
      calc x_free + (a • S u + b • S v)
          = (a • x_free + b • x_free) + (a • S u + b • S v) := by rw [hx]
        _ = (a • x_free + a • S u) + (b • x_free + b • S v) := by abel
    have hrun_ae : ∀ᵐ z ∂ν_ρ, ℓ ((x_free + S (a • u + b • v)) z) ((a • u + b • v) z) ≤
        a * ℓ ((x_free + S u) z) (u z) + b * ℓ ((x_free + S v) z) (v z) := by
      rw [hlin]
      filter_upwards [Lp.coeFn_add (a • (x_free + S u)) (b • (x_free + S v)),
        Lp.coeFn_smul a (x_free + S u), Lp.coeFn_smul b (x_free + S v),
        Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v]
        with z h1 h2 h3 h4 h5 h6
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply,
        h4, Pi.add_apply, h5, h6, Pi.smul_apply, Pi.smul_apply]
      exact hℓ_conv.2 (Set.mem_univ ((x_free + S u) z, u z))
        (Set.mem_univ ((x_free + S v) z, v z)) ha hb hab
    have h := integral_mono_ae (h_run_int _)
      (((h_run_int u).const_mul a).add ((h_run_int v).const_mul b)) hrun_ae
    have hrhs : ∫ z, (a * ℓ ((x_free + S u) z) (u z) + b * ℓ ((x_free + S v) z) (v z)) ∂ν_ρ =
        a * ∫ z, ℓ ((x_free + S u) z) (u z) ∂ν_ρ + b * ∫ z, ℓ ((x_free + S v) z) (v z) ∂ν_ρ := by
      rw [integral_add (f := fun z ↦ a * ℓ ((x_free + S u) z) (u z))
        (g := fun z ↦ b * ℓ ((x_free + S v) z) (v z))
        ((h_run_int u).const_mul a) ((h_run_int v).const_mul b),
        integral_const_mul, integral_const_mul]
    exact h.trans_eq hrhs
  have hJ_lsc : ∀ M : ℝ, IsClosed {u ∈ K | J u ≤ M} := fun M ↦ by
    refine isSeqClosed_iff_isClosed.mp fun seq u hmem hlim ↦ ?_
    refine ⟨hK_closed.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ (hmem n).1), ?_⟩
    have hlim_X : Tendsto (fun n ↦ x_free + S (seq n)) atTop (𝓝 (x_free + S u)) :=
      tendsto_const_nhds.add ((S.continuous.tendsto u).comp hlim)
    have htin_u : TendstoInMeasure ν_ρ (fun n z ↦ seq n z) atTop (fun z ↦ u z) :=
      tendstoInMeasure_of_tendsto_lp hlim
    have htin_X : TendstoInMeasure ν_ρ (fun n z ↦ (x_free + S (seq n)) z) atTop
        (fun z ↦ (x_free + S u) z) :=
      tendstoInMeasure_of_tendsto_lp hlim_X
    obtain ⟨ns₁, hns₁_mono, hns₁_u⟩ := htin_u.exists_seq_tendsto_ae
    have htin_X1 : TendstoInMeasure ν_ρ (fun k z ↦ (x_free + S (seq (ns₁ k))) z) atTop
        (fun z ↦ (x_free + S u) z) := fun ε hε ↦ (htin_X ε hε).comp hns₁_mono.tendsto_atTop
    obtain ⟨ns₂, hns₂_mono, hns₂_X⟩ := htin_X1.exists_seq_tendsto_ae
    let ns := ns₁ ∘ ns₂
    have h_ae_u : ∀ᵐ z ∂ν_ρ, Tendsto (fun k ↦ seq (ns k) z) atTop (𝓝 (u z)) :=
      hns₁_u.mono fun z hz ↦ hz.comp hns₂_mono.tendsto_atTop
    let ψ (x : MultiState d) (v : MultiState p) : ℝ := ℓ x v + C₀
    have hψ_nn (x : MultiState d) (v : MultiState p) : 0 ≤ ψ x v := by
      dsimp only [ψ]; linarith [hℓ_lb_const x v]
    have hfatou : ∫⁻ z, ENNReal.ofReal (ψ ((x_free + S u) z) (u z)) ∂ν_ρ ≤
        liminf (fun k ↦ ∫⁻ z, ENNReal.ofReal (ψ ((x_free + S (seq (ns k))) z) (seq (ns k) z)) ∂ν_ρ)
          atTop := by
      have hlim_en : ∀ᵐ z ∂ν_ρ,
          Tendsto (fun k ↦ ENNReal.ofReal (ψ ((x_free + S (seq (ns k))) z) (seq (ns k) z))) atTop
            (𝓝 (ENNReal.ofReal (ψ ((x_free + S u) z) (u z)))) := by
        filter_upwards [hns₂_X, h_ae_u] with z hX hu
        exact (ENNReal.continuous_ofReal.tendsto _).comp
          (((hℓ_cont.add continuous_const).tendsto _).comp (hX.prodMk_nhds hu))
      calc ∫⁻ z, ENNReal.ofReal (ψ ((x_free + S u) z) (u z)) ∂ν_ρ
          = ∫⁻ z, liminf (fun k ↦ ENNReal.ofReal (ψ ((x_free + S (seq (ns k))) z)
              (seq (ns k) z))) atTop ∂ν_ρ :=
            lintegral_congr_ae (hlim_en.mono fun z hz ↦ hz.liminf_eq.symm)
        _ ≤ liminf (fun k ↦ ∫⁻ z, ENNReal.ofReal (ψ ((x_free + S (seq (ns k))) z)
              (seq (ns k) z)) ∂ν_ρ) atTop :=
            lintegral_liminf_le' fun k ↦ ENNReal.measurable_ofReal.comp_aemeasurable
              (((hℓ_cont.add continuous_const).comp_aestronglyMeasurable
                ((Lp.aestronglyMeasurable _).prodMk (Lp.aestronglyMeasurable _))).aemeasurable)
    have hle_k (k : ℕ) : ∫⁻ z, ENNReal.ofReal (ψ ((x_free + S (seq (ns k))) z) (seq (ns k) z)) ∂ν_ρ
        ≤ ENNReal.ofReal (M + (1 / ρ) * C₀) := by
      have heq_k : ENNReal.ofReal (∫ z, ψ ((x_free + S (seq (ns k))) z) (seq (ns k) z) ∂ν_ρ) =
          ∫⁻ z, ENNReal.ofReal (ψ ((x_free + S (seq (ns k))) z) (seq (ns k) z)) ∂ν_ρ :=
        ofReal_integral_eq_lintegral_ofReal ((h_run_int _).add (integrable_const C₀))
          (Eventually.of_forall fun _ ↦ hψ_nn _ _)
      rw [← heq_k]
      refine ENNReal.ofReal_le_ofReal ?_
      change ∫ z, (ℓ _ _ + C₀) ∂ν_ρ ≤ _
      rw [integral_add (h_run_int _) (integrable_const C₀)]
      have hm0 : ∫ _z : ℝ≥0 × Ω, C₀ ∂ν_ρ = (1 / ρ) * C₀ := by simp [hmass_ρ, smul_eq_mul]
      rw [hm0]; linarith [(hmem (ns k)).2]
    have hM_nn : 0 ≤ M + (1 / ρ) * C₀ := by
      have hm0 : ∫ _z : ℝ≥0 × Ω, C₀ ∂ν_ρ = (1 / ρ) * C₀ := by simp [hmass_ρ, smul_eq_mul]
      have h1 : 0 ≤ ∫ z, (ℓ ((x_free + S (seq 0)) z) (seq 0 z) + C₀) ∂ν_ρ :=
        integral_nonneg fun _ ↦ hψ_nn _ _
      rw [integral_add (h_run_int _) (integrable_const C₀), hm0] at h1
      linarith [(hmem 0).2]
    have hreal : ∫ z, ψ ((x_free + S u) z) (u z) ∂ν_ρ ≤ M + (1 / ρ) * C₀ :=
      (ENNReal.ofReal_le_ofReal_iff hM_nn).mp (by
        have heq_u : ENNReal.ofReal (∫ z, ψ ((x_free + S u) z) (u z) ∂ν_ρ) =
            ∫⁻ z, ENNReal.ofReal (ψ ((x_free + S u) z) (u z)) ∂ν_ρ :=
          ofReal_integral_eq_lintegral_ofReal ((h_run_int u).add (integrable_const C₀))
            (Eventually.of_forall fun _ ↦ hψ_nn _ _)
        rw [heq_u]
        exact hfatou.trans (liminf_le_of_frequently_le' (Eventually.of_forall hle_k).frequently))
    change ∫ z, (ℓ _ _ + C₀) ∂ν_ρ ≤ _ at hreal
    rw [integral_add (h_run_int u) (integrable_const C₀)] at hreal
    have hm0 : ∫ _z : ℝ≥0 × Ω, C₀ ∂ν_ρ = (1 / ρ) * C₀ := by simp [hmass_ρ, smul_eq_mul]
    rw [hm0] at hreal
    change ∫ z, _ ∂ν_ρ ≤ M
    linarith
  have hJ_coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ K, J u ≤ M → ‖u‖ ≤ R := fun M ↦ by
    refine ⟨Real.sqrt (max 0 ((M + (1 / ρ) * C₀) / c)), fun u _ hu ↦ ?_⟩
    have hm := integral_mono (((Lp.memLp u).norm.integrable_sq.const_mul c).sub
      (integrable_const C₀)) (h_run_int u) fun z ↦ hℓ_lb _ _
    change ∫ z, (c * ‖u z‖ ^ 2 - C₀) ∂ν_ρ ≤ _ at hm
    rw [integral_sub ((Lp.memLp u).norm.integrable_sq.const_mul c) (integrable_const C₀),
      integral_const_mul] at hm
    have hnorm_u : ∫ z, ‖u z‖ ^ 2 ∂ν_ρ = ‖u‖ ^ 2 := lp_two_norm_sq_eq u
    have hm0 : ∫ _z : ℝ≥0 × Ω, C₀ ∂ν_ρ = (1 / ρ) * C₀ := by simp [hmass_ρ, smul_eq_mul]
    rw [hnorm_u, hm0] at hm
    have hsq : ‖u‖ ^ 2 ≤ (M + (1 / ρ) * C₀) / c := by rw [le_div_iff₀ hc]; linarith
    exact (Real.le_sqrt (norm_nonneg u) (le_max_left _ _)).mpr (hsq.trans (le_max_right _ _))
  exact exists_optimal_nonlinear_control_hilbert hK_ne hJ_conv hJ_lsc hJ_coercive

end DiscountedInfiniteHorizon

section CompactRelaxedHelper

/-- Auxiliary lemma: on any compact Hausdorff Borel control space `U`, any continuous (possibly
nonconvex) functional of the form `ν ↦ ∫ u, ℓ u ∂ν + g (∫ u, ℓ u ∂ν)` attains its minimum on
`ProbabilityMeasure U`. -/
theorem isMinOn_nonconvex_relaxed_young_compact {U : Type*}
    [TopologicalSpace U] [T2Space U] [CompactSpace U] [Nonempty U]
    [MeasurableSpace U] [BorelSpace U]
    (ℓ : U →ᵇ ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ νStar : ProbabilityMeasure U,
      ∀ ν : ProbabilityMeasure U,
        (∫ u, ℓ u ∂(νStar : Measure U)) + g (∫ u, ℓ u ∂(νStar : Measure U)) ≤
          (∫ u, ℓ u ∂(ν : Measure U)) + g (∫ u, ℓ u ∂(ν : Measure U)) := by
  have hcont : Continuous (fun ν : ProbabilityMeasure U ↦ ∫ u, ℓ u ∂ν) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction ℓ
  have hJ : Continuous (fun ν : ProbabilityMeasure U ↦
      (∫ u, ℓ u ∂ν) + g (∫ u, ℓ u ∂ν)) := hcont.add (hg.comp hcont)
  have hne : (Set.univ : Set (ProbabilityMeasure U)).Nonempty :=
    ⟨⟨Measure.dirac (Classical.arbitrary U), inferInstance⟩, Set.mem_univ _⟩
  obtain ⟨νStar, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hJ.continuousOn
  exact ⟨νStar, fun ν ↦ hmin (Set.mem_univ ν)⟩

end CompactRelaxedHelper

end OptimizationDynamics.OptimalControl.Stochastic
