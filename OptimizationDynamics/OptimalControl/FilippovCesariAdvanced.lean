/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.MeasureTheory.Function.L2Space
import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinSmulian
import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.SupportWeakL1
import OptimizationDynamics.Foundations.Topology.ContinuousMap.Ascoli
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import OptimizationDynamics.OptimalControl.OpenLoop
import OptimizationDynamics.OptimalControl.FilippovCesari

/-! # Unbounded and state-constrained Filippov–Cesari existence theorems (`13.12`)

Extends `OptimizationDynamics.OptimalControl.FilippovCesari` in two directions ([cesari1983]):
1. **Unbounded σ-compact Polish control selection**
   (`exists_unbounded_filippov_measurable_selection`) via Kuratowski–Ryll-Nardzewski
   (`exists_measurable_forall_mem`).
2. **State- and endpoint-constrained Filippov–Cesari existence** with lower semicontinuous terminal
   cost (`exists_constrained_filippov_cesari_optimal_control`).
3. **Unbounded Tonelli–Cesari existence** over closed (possibly unbounded) control subsets of
   finite-dimensional normed spaces under superlinear coercivity `θ(‖u‖) ≤ L t x u`
   (`θ(r) / r → +∞`) and linear-in-control velocity growth `‖f t x u‖ ≤ C * (1 + ‖x‖ + ‖u‖)`
   (`exists_unbounded_filippov_cesari_optimal_control`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace OptimizationDynamics.OptimalControl

section UnboundedSelection

/-- **Filippov implicit measurable selection over σ-compact Polish control spaces** ([cesari1983]).
Drops the `[CompactSpace U]` requirement of `filippov_measurable_selection` by writing every open
set in a σ-compact Polish space as a countable union of compact sets and invoking
Kuratowski–Ryll-Nardzewski. -/
@[main_result, cite cesari1983
  "Chapter 8, Section 8.2, Unbounded Filippov implicit selection lemma"]
theorem exists_unbounded_filippov_measurable_selection
    {U E : Type*} [TopologicalSpace U] [SigmaCompactSpace U] [PolishSpace U]
    [MeasurableSpace U] [BorelSpace U]
    [MetricSpace E] [SecondCountableTopology E]
    {f : ℝ → U → E} {L : ℝ → U → ℝ} {v : ℝ → E} {r : ℝ → ℝ}
    (hf_meas : ∀ u, @Measurable ℝ E _ (borel E) (fun t ↦ f t u))
    (hf_cont : ∀ t, Continuous (fun u ↦ f t u))
    (hL_meas : ∀ u, Measurable (fun t ↦ L t u))
    (hL_cont : ∀ t, Continuous (fun u ↦ L t u))
    (hv_meas : @Measurable ℝ E _ (borel E) v)
    (hr_meas : Measurable r)
    (hex : ∀ t : ℝ, ∃ u : U, f t u = v t ∧ L t u ≤ r t) :
    ∃ u : ℝ → U, Measurable u ∧ ∀ t : ℝ, f t (u t) = v t ∧ L t (u t) ≤ r t := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable U
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let M : ℝ → Set U := fun t ↦ {u : U | f t u = v t ∧ L t u ≤ r t}
  have hclosed : ∀ t, IsClosed (M t) := fun t ↦
    (isClosed_eq (hf_cont t) continuous_const).inter (isClosed_le (hL_cont t) continuous_const)
  have h_cpt : ∀ {K : Set U}, IsCompact K → MeasurableSet {t : ℝ | (M t ∩ K).Nonempty} := by
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    have : Nonempty K := hKne.coe_sort
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq K
    have heq : {t : ℝ | (M t ∩ K).Nonempty} =
        ⋂ k : ℕ, ⋃ m : ℕ, {t : ℝ | dist (f t (d m : U)) (v t) < 1 / ((k : ℝ) + 1) ∧
          L t (d m : U) < r t + 1 / ((k : ℝ) + 1)} := by
      ext t; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
      constructor
      · rintro ⟨u, ⟨hfu, hLu⟩, huK⟩ k
        have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        have hU1 : IsOpen {w : U | dist (f t w) (v t) < 1 / ((k : ℝ) + 1)} :=
          isOpen_lt ((hf_cont t).dist continuous_const) continuous_const
        have hU2 : IsOpen {w : U | L t w < r t + 1 / ((k : ℝ) + 1)} :=
          isOpen_lt (hL_cont t) continuous_const
        have hmem : (⟨u, huK⟩ : K) ∈ ((↑) : K → U) ⁻¹'
            ({w : U | dist (f t w) (v t) < 1 / ((k : ℝ) + 1)} ∩
              {w : U | L t w < r t + 1 / ((k : ℝ) + 1)}) :=
          ⟨by simpa [hfu] using hk, lt_of_le_of_lt hLu (lt_add_of_pos_right (r t) hk)⟩
        obtain ⟨m, hm⟩ := hd.exists_mem_open ((hU1.inter hU2).preimage continuous_subtype_val)
          ⟨⟨u, huK⟩, hmem⟩
        exact ⟨m, hm⟩
      · intro happrox
        choose mseq hm using happrox
        obtain ⟨u, huK, φ, hφ, hlimU⟩ := hK.tendsto_subseq (fun k ↦ (d (mseq k)).2)
        have hdist_lim : Tendsto (fun j ↦ dist (f t (d (mseq (φ j)) : U)) (v t)) atTop
            (𝓝 (dist (f t u) (v t))) :=
          ((hf_cont t).tendsto u |>.comp hlimU).dist tendsto_const_nhds
        have hdist_zero : Tendsto (fun j ↦ 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
        have hfu : f t u = v t := dist_eq_zero.mp (le_antisymm
          (le_of_tendsto_of_tendsto hdist_lim hdist_zero
            (Eventually.of_forall fun j ↦ (hm (φ j)).1.le))
          dist_nonneg)
        have hL_lim : Tendsto (fun j ↦ L t (d (mseq (φ j)) : U)) atTop (𝓝 (L t u)) :=
          (hL_cont t).tendsto u |>.comp hlimU
        have hLu : L t u ≤ r t :=
          le_of_tendsto_of_tendsto hL_lim
            (by simpa using tendsto_const_nhds.add hdist_zero)
            (Eventually.of_forall fun j ↦ (hm (φ j)).2.le)
        exact ⟨u, ⟨hfu, hLu⟩, huK⟩
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun m ↦ ?_
    exact (measurableSet_lt ((hf_meas _).dist hv_meas) measurable_const).inter
      (measurableSet_lt (hL_meas _) (hr_meas.add measurable_const))
  have heff : Correspondence.IsEffrosMeasurable M := by
    intro W hW
    rcases Wᶜ.eq_empty_or_nonempty with hWc_empty | hWc_ne
    · have hW_univ : W = univ := by
        rw [← compl_compl W, hWc_empty, compl_empty]
      rw [hW_univ]
      have : {t : ℝ | (M t ∩ univ).Nonempty} = univ := by
        ext t; simp only [Set.mem_ofPred_eq, inter_univ, mem_univ, iff_true]; exact hex t
      change MeasurableSet {t : ℝ | (M t ∩ univ).Nonempty}
      rw [this]; exact MeasurableSet.univ
    · let K : ℕ → ℕ → Set U :=
        fun n k ↦ compactCovering U n ∩ {u : U | 1 / ((k : ℝ) + 1) ≤ infDist u Wᶜ}
      have hK_cpt : ∀ n k, IsCompact (K n k) := fun n k ↦
        (isCompact_compactCovering U n).inter_right
          (isClosed_le continuous_const (continuous_infDist_pt Wᶜ))
      have hW_eq : W = ⋃ (n : ℕ) (k : ℕ), K n k := by
        ext u; simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, K]
        constructor
        · intro hu
          obtain ⟨n, hn⟩ := mem_iUnion.mp (iUnion_compactCovering U ▸ mem_univ u)
          have hpos : 0 < infDist u Wᶜ :=
            (hW.isClosed_compl.notMem_iff_infDist_pos hWc_ne).mp (not_not.mpr hu)
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
          exact ⟨n, k, hn, hk.le⟩
        · rintro ⟨_, k, _, hk⟩
          by_contra hu
          have hz : infDist u Wᶜ = 0 := infDist_zero_of_mem hu
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
      have hset : {t : ℝ | (M t ∩ W).Nonempty} =
          ⋃ (n : ℕ) (k : ℕ), {t : ℝ | (M t ∩ K n k).Nonempty} := by
        rw [hW_eq]; ext t
        simp only [mem_ofPred_eq, mem_iUnion, Set.Nonempty, mem_inter_iff]
        constructor
        · rintro ⟨u, huM, n, k, huK⟩; exact ⟨n, k, u, huM, huK⟩
        · rintro ⟨n, k, u, huM, huK⟩; exact ⟨u, huM, n, k, huK⟩
      change MeasurableSet {t : ℝ | (M t ∩ W).Nonempty}
      rw [hset]
      exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun k ↦ h_cpt (hK_cpt n k)
  exact Correspondence.exists_measurable_forall_mem hclosed hex heff

end UnboundedSelection

section ConstrainedDefinitions

/-- Constrained Bolza admissible pair on `[a, b]` with path constraint `K_state`, terminal
constraint `K_end`, and control constraint `U_set`. -/
def IsConstrainedBolzaAdmissible {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace V]
    (f : ℝ → E → V → E) (a b : ℝ) (x₀ : E)
    (K_state K_end : Set E) (U_set : Set V)
    (x : ℝ → E) (u : ℝ → V) : Prop :=
  Measurable u ∧ (∀ t ∈ Icc a b, u t ∈ U_set) ∧ x a = x₀ ∧
    AbsolutelyContinuousOnInterval x a b ∧
    (∀ t ∈ Icc a b, x t ∈ K_state) ∧ x b ∈ K_end ∧
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f t (x t) (u t)) t

private lemma integrableOn_comp_cont_meas' {E V Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MetricSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {g : ℝ → E → V → Y} {a b : ℝ} (hab : a ≤ b)
    (hg_cont : Continuous (fun p : (ℝ × E) × V ↦ g p.1.1 p.1.2 p.2))
    {x : ℝ → E} {u : ℝ → V} (hx_cont : ContinuousOn x (Icc a b)) (hu_meas : Measurable u)
    {m : ℝ → ℝ} (hm_int : IntegrableOn m (Icc a b))
    (hbound : ∀ᵐ t ∂volume.restrict (Icc a b), ‖g t (x t) (u t)‖ ≤ m t) :
    IntegrableOn (fun t ↦ g t (x t) (u t)) (Icc a b) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  let xC : C(Icc a b, E) :=
    ⟨fun t : Icc a b ↦ x t, continuousOn_iff_continuous_domRestrict.mp hx_cont⟩
  let xExt : ℝ → E := fun t ↦ xC (projIcc a b hab t)
  have hxExt_cont : Continuous xExt := xC.continuous.comp continuous_projIcc
  have hcomp_meas : Measurable (fun t : ℝ ↦ g t (xExt t) (u t)) :=
    hg_cont.measurable.comp ((measurable_id.prodMk hxExt_cont.measurable).prodMk hu_meas)
  have h_ae_eq : (fun t ↦ g t (x t) (u t)) =ᵐ[volume.restrict (Icc a b)]
      (fun t ↦ g t (xExt t) (u t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change g t (x t) (u t) = g t (xC (projIcc a b hab t)) (u t)
    rw [projIcc_of_mem hab ht]; rfl
  exact hm_int.mono' (hcomp_meas.aestronglyMeasurable.congr h_ae_eq.symm) hbound

lemma weakL2_diag_subseq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} {v : ℕ → ℕ → ℝ → H} {B : ℕ → ℝ}
    (hv_meas : ∀ K n, AEStronglyMeasurable (v K n) (volume.restrict (Icc a b)))
    (hv_bd : ∀ K n, ∀ᵐ t ∂volume.restrict (Icc a b), ‖v K n t‖ ≤ B K) :
    ∃ (φ : ℕ → ℕ) (w : ℕ → ℝ → H), StrictMono φ ∧
      (∀ K, IntegrableOn (w K) (Icc a b)) ∧
      (∀ K, ∀ᵐ t ∂volume.restrict (Icc a b), ‖w K t‖ ≤ max (B K) 0) ∧
      ∀ K (g : ℝ → H), AEStronglyMeasurable g (volume.restrict (Icc a b)) →
        (∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), ‖g t‖ ≤ C) →
        Tendsto (fun j ↦ ∫ t in Icc a b, ⟪g t, v K (φ j) t⟫) atTop
          (𝓝 (∫ t in Icc a b, ⟪g t, w K t⟫)) := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp)
  have hmem : ∀ K n, MemLp (v K n) 2 μ := fun K n ↦
    MemLp.of_bound (hv_meas K n) (B K) (hv_bd K n)
  let seq : ℕ → ℕ → Lp H 2 μ := fun K n ↦ (hmem K n).toLp (v K n)
  have hstep : ∀ K (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ L_K : Lp H 2 μ,
        Tendsto (fun j ↦ toWeakSpace ℝ (Lp H 2 μ) (seq K (ψ (ρ j)))) atTop
          (𝓝 (toWeakSpace ℝ (Lp H 2 μ) L_K)) := by
    intro K ψ _
    have hbdd : Bornology.IsBounded (range fun n ↦ seq K (ψ n)) := by
      refine (isBounded_closedBall (x := (0 : Lp H 2 μ))
        (r := max (B K) 0 * (μ univ).toReal ^ ((1 : ℝ) / 2))).subset ?_
      rintro _ ⟨n, rfl⟩
      rw [mem_closedBall, dist_zero_right, Lp.norm_def]
      have h_e : eLpNorm (seq K (ψ n)) 2 μ ≤
          ENNReal.ofReal (max (B K) 0) * μ univ ^ ((1 : ℝ) / 2) := by
        have h1 := eLpNorm_le_of_ae_bound (p := 2) (μ := μ) (hv_meas K (ψ n)) (C := max (B K) 0)
          ((hv_bd K (ψ n)).mono fun t ht ↦ ht.trans (le_max_left _ _))
        rw [eLpNorm_congr_ae (hmem K (ψ n)).coeFn_toLp, mul_comm]
        simpa using h1
      have h_fin : ENNReal.ofReal (max (B K) 0) * μ univ ^ ((1 : ℝ) / 2) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
          (measure_ne_top μ univ))
      calc (eLpNorm (seq K (ψ n)) 2 μ).toReal
          ≤ (ENNReal.ofReal (max (B K) 0) * μ univ ^ ((1 : ℝ) / 2)).toReal :=
            ENNReal.toReal_mono h_fin h_e
        _ = max (B K) 0 * (μ univ).toReal ^ ((1 : ℝ) / 2) := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right _ _),
              ← ENNReal.toReal_rpow]
    obtain ⟨L_K, ρ, hρ, hlim⟩ :=
      NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence hbdd
    exact ⟨ρ, hρ, L_K, hlim⟩
  let recStep : ∀ K : ℕ, {ψ : ℕ → ℕ // StrictMono ψ} →
      {ρ : ℕ → ℕ // StrictMono ρ} × Lp H 2 μ := fun K ψ ↦
    let h := hstep K ψ.1 ψ.2
    (⟨h.choose, h.choose_spec.1⟩, h.choose_spec.2.choose)
  let chains : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun K prev ↦
      let p := recStep K prev
      ⟨prev.1 ∘ p.1.1, prev.2.comp p.1.2⟩
  let lims : ℕ → Lp H 2 μ := fun K ↦ (recStep K (chains K)).2
  let φ : ℕ → ℕ := fun n ↦ (chains (n + 1)).1 n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have h1 : φ n < (chains (n + 1)).1 (n + 1) := (chains (n + 1)).2 (Nat.lt_succ_self n)
    have h2 : (chains (n + 1)).1 (n + 1) ≤ (chains (n + 2)).1 (n + 1) := by
      change (chains (n + 1)).1 (n + 1) ≤
        (chains (n + 1)).1 ((recStep (n + 1) (chains (n + 1))).1.1 (n + 1))
      exact (chains (n + 1)).2.monotone ((recStep (n + 1) (chains (n + 1))).1.2.id_le (n + 1))
    exact lt_of_lt_of_le h1 h2
  have hsubseq_tail : ∀ K, ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ j, φ (j + K) = (chains (K + 1)).1 (τ j) := by
    intro K
    have hfac : ∀ m, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ j, (chains (K + 1 + m)).1 j = (chains (K + 1)).1 (σ j) := by
      intro m; induction m with
      | zero => exact ⟨id, strictMono_id, fun _ ↦ rfl⟩
      | succ m ih =>
        obtain ⟨σ, hσ, hσ_eq⟩ := ih
        exact ⟨σ ∘ (recStep (K + 1 + m) (chains (K + 1 + m))).1.1,
          hσ.comp (recStep (K + 1 + m) (chains (K + 1 + m))).1.2,
          fun j ↦ hσ_eq _⟩
    choose σ hσ_mono hσ_eq using hfac
    have hτ_val : ∀ j, φ (j + K) = (chains (K + 1)).1 (σ j (j + K)) := fun j ↦ by
      change (chains (j + K + 1)).1 (j + K) = _
      have heq : j + K + 1 = K + 1 + j := by omega
      rw [heq]; exact hσ_eq j (j + K)
    refine ⟨fun j ↦ σ j (j + K), strictMono_nat_of_lt_succ fun j ↦ ?_, hτ_val⟩
    exact (chains (K + 1)).2.lt_iff_lt.mp (by
      rw [← hτ_val j, ← hτ_val (j + 1)]
      exact hφ_mono (by omega))
  have hconv : ∀ K, Tendsto (fun j ↦ toWeakSpace ℝ (Lp H 2 μ) (seq K (φ j))) atTop
      (𝓝 (toWeakSpace ℝ (Lp H 2 μ) (lims K))) := by
    intro K
    obtain ⟨τ, hτ, hτ_eq⟩ := hsubseq_tail K
    have hbase : Tendsto (fun j ↦
        toWeakSpace ℝ (Lp H 2 μ) (seq K ((chains (K + 1)).1 j)))
        atTop (𝓝 (toWeakSpace ℝ (Lp H 2 μ) (lims K))) :=
      (hstep K (chains K).1 (chains K).2).choose_spec.2.choose_spec
    have hshift : Tendsto (fun j ↦ toWeakSpace ℝ (Lp H 2 μ) (seq K (φ (j + K)))) atTop
        (𝓝 (toWeakSpace ℝ (Lp H 2 μ) (lims K))) :=
      (hbase.comp hτ.tendsto_atTop).congr fun j ↦ by simp [hτ_eq j]
    exact (tendsto_add_atTop_iff_nat K).mp hshift
  let w : ℕ → ℝ → H := fun K ↦ (lims K : ℝ → H)
  have hw_int : ∀ K, IntegrableOn (w K) (Icc a b) := fun K ↦
    (Lp.memLp (lims K)).integrable one_le_two
  have hinner_lim : ∀ K (g : ℝ → H), AEStronglyMeasurable g μ →
      (∃ C : ℝ, ∀ᵐ t ∂μ, ‖g t‖ ≤ C) →
      Tendsto (fun j ↦ ∫ t in Icc a b, ⟪g t, v K (φ j) t⟫) atTop
        (𝓝 (∫ t in Icc a b, ⟪g t, w K t⟫)) := by
    intro K g hg ⟨C, hC⟩
    have hg_mem : MemLp g 2 μ := MemLp.of_bound hg C hC
    let gL : Lp H 2 μ := hg_mem.toLp g
    have ht : Tendsto (fun j ↦ ⟪gL, seq K (φ j)⟫) atTop (𝓝 ⟪gL, lims K⟫) := by
      have h := (tendsto_toWeakSpace_iff.mp (hconv K))
        (InnerProductSpace.toDual ℝ (Lp H 2 μ) gL)
      simpa only [InnerProductSpace.toDual_apply_apply] using h
    have h_lhs : ∀ j, ⟪gL, seq K (φ j)⟫ = ∫ t in Icc a b, ⟪g t, v K (φ j) t⟫ := fun j ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp, (hmem K (φ j)).coeFn_toLp] with t h1 h2
      rw [h1, h2]
    have h_rhs : ⟪gL, lims K⟫ = ∫ t in Icc a b, ⟪g t, w K t⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp] with t h1
      rw [h1]
    simpa only [h_lhs, h_rhs] using ht
  have hw_bd : ∀ K, ∀ᵐ t ∂μ, ‖w K t‖ ≤ max (B K) 0 := by
    intro K
    rw [ae_iff]
    by_contra hpos
    let A : Set ℝ := {t : ℝ | max (B K) 0 < ‖w K t‖}
    have hA_meas : NullMeasurableSet A μ :=
      (hw_int K).aestronglyMeasurable.norm.aemeasurable.nullMeasurable measurableSet_Ioi
    let g : ℝ → H := A.indicator fun t ↦ (‖w K t‖⁻¹) • w K t
    have hg_meas : AEStronglyMeasurable g μ :=
      (((hw_int K).aestronglyMeasurable.norm.aemeasurable.inv).aestronglyMeasurable.smul
        (hw_int K).aestronglyMeasurable).indicator₀ hA_meas
    have hg_bd : ∀ᵐ t ∂μ, ‖g t‖ ≤ 1 := Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ A
      · have hp : 0 < ‖w K t‖ := lt_of_le_of_lt (le_max_right _ _) ht
        rw [show g t = ‖w K t‖⁻¹ • w K t by simp [g, ht],
          norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
      · simp [g, ht]
    have ht_lim := hinner_lim K g hg_meas ⟨1, hg_bd⟩
    have hle_j : ∀ j, ∫ t in Icc a b, ⟪g t, v K (φ j) t⟫ ≤ max (B K) 0 * (μ A).toReal := by
      intro j
      have h_int_rhs : IntegrableOn (A.indicator fun _ ↦ max (B K) 0) (Icc a b) :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator₀ hA_meas
      have h_int_lhs : Integrable (fun t ↦ ⟪g t, v K (φ j) t⟫) μ := by
        have hv_i : Integrable (v K (φ j)) μ := (hmem K (φ j)).integrable one_le_two
        refine (hv_i.norm).mono'
          (continuous_inner.comp_aestronglyMeasurable (hg_meas.prodMk (hv_meas K (φ j)))) ?_
        filter_upwards [hg_bd] with t ht
        exact (norm_inner_le_norm _ _).trans (by
          simpa using mul_le_mul_of_nonneg_right ht (norm_nonneg (v K (φ j) t)))
      calc ∫ t in Icc a b, ⟪g t, v K (φ j) t⟫
          ≤ ∫ t in Icc a b, A.indicator (fun _ ↦ max (B K) 0) t := by
            refine integral_mono_ae h_int_lhs h_int_rhs ?_
            filter_upwards [hv_bd K (φ j), hg_bd] with t hvt hgt
            by_cases ht : t ∈ A
            · rw [indicator_of_mem ht]
              refine (real_inner_le_norm _ _).trans ?_
              have h1 : ‖v K (φ j) t‖ ≤ max (B K) 0 := hvt.trans (le_max_left (B K) 0)
              have h2 : ‖g t‖ * ‖v K (φ j) t‖ ≤ 1 * max (B K) 0 :=
                mul_le_mul hgt h1 (norm_nonneg _) zero_le_one
              exact h2.trans_eq (one_mul _)
            · simp [g, ht]
        _ = max (B K) 0 * (μ A).toReal := by
            rw [integral_indicator₀ hA_meas, setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    have h_rhs_le : ∫ t in Icc a b, ⟪g t, w K t⟫ ≤ max (B K) 0 * (μ A).toReal :=
      le_of_tendsto ht_lim (Eventually.of_forall hle_j)
    have h_rhs_eq : ∫ t in Icc a b, ⟪g t, w K t⟫ = ∫ t in A, ‖w K t‖ ∂μ := by
      have : (fun t ↦ ⟪g t, w K t⟫) = A.indicator (fun t ↦ ‖w K t‖) := by
        ext t; by_cases ht : t ∈ A
        · have hp : 0 < ‖w K t‖ := lt_of_le_of_lt (le_max_right _ _) ht
          simp only [g, indicator_of_mem ht, real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
          field_simp
        · simp [g, ht]
      rw [this, integral_indicator₀ hA_meas]
    have h_strict : max (B K) 0 * (μ A).toReal < ∫ t in A, ‖w K t‖ ∂μ := by
      have h_sub : 0 < ∫ t in A, (‖w K t‖ - max (B K) 0) ∂μ := by
        rw [integral_pos_iff_support_of_nonneg_ae]
        · have hsupp : Function.support (fun t ↦ ‖w K t‖ - max (B K) 0) ∩ A = A := by
            ext t; simp only [mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero]
            exact ⟨fun h ↦ h.2, fun ht ↦ ⟨ne_of_gt ht, ht⟩⟩
          have hsup_nm : NullMeasurableSet (Function.support (fun t ↦ ‖w K t‖ - max (B K) 0)) μ :=
            ((hw_int K).norm.aestronglyMeasurable.sub
              aestronglyMeasurable_const).aemeasurable.nullMeasurable
              (isOpen_ne_fun continuous_id continuous_const).measurableSet
          rw [Measure.restrict_apply₀
            (hsup_nm.mono_ac Measure.restrict_le_self.absolutelyContinuous), hsupp]
          exact pos_iff_ne_zero.mpr (by simpa [A, not_le] using hpos)
        · filter_upwards [ae_restrict_mem₀ hA_meas] with t ht
          exact sub_nonneg.mpr (le_of_lt ht)
        · have hwA : Integrable (fun t ↦ ‖w K t‖) (μ.restrict A) :=
            (hw_int K).norm.mono_measure Measure.restrict_le_self
          have hcA : Integrable (fun _ : ℝ ↦ max (B K) 0) (μ.restrict A) :=
            integrableOn_const (hs := measure_ne_top μ A)
          exact hwA.sub hcA
      have hwA : Integrable (fun t ↦ ‖w K t‖) (μ.restrict A) :=
        (hw_int K).norm.mono_measure Measure.restrict_le_self
      have hcA : Integrable (fun _ : ℝ ↦ max (B K) 0) (μ.restrict A) :=
        integrableOn_const (hs := measure_ne_top μ A)
      rw [integral_sub hwA hcA, setIntegral_const, smul_eq_mul, mul_comm, Measure.real] at h_sub
      linarith
    linarith
  exact ⟨φ, w, hφ_mono, hw_int, hw_bd, hinner_lim⟩

lemma integral_norm_le_of_forall_inner_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b M : ℝ} {f : ℝ → H}
    (hf_int : IntegrableOn f (Icc a b))
    (h : ∀ g : ℝ → H, AEStronglyMeasurable g (volume.restrict (Icc a b)) →
      (∀ᵐ t ∂volume.restrict (Icc a b), ‖g t‖ ≤ 1) →
      ∫ t in Icc a b, ⟪g t, f t⟫ ≤ M) :
    ∫ t in Icc a b, ‖f t‖ ≤ M := by
  let g : ℝ → H := fun t ↦ (‖f t‖⁻¹) • f t
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Icc a b)) :=
    (hf_int.aestronglyMeasurable.norm.aemeasurable.inv).aestronglyMeasurable.smul
      hf_int.aestronglyMeasurable
  have hg_bd : ∀ᵐ t ∂volume.restrict (Icc a b), ‖g t‖ ≤ 1 := Eventually.of_forall fun t ↦ by
    by_cases h0 : f t = 0
    · simp [g, h0]
    · have hp : 0 < ‖f t‖ := norm_pos_iff.mpr h0
      rw [show g t = ‖f t‖⁻¹ • f t from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hp.ne']
  have h_eq : ∫ t in Icc a b, ⟪g t, f t⟫ = ∫ t in Icc a b, ‖f t‖ := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases h0 : f t = 0
    · simp [g, h0]
    · have hp : 0 < ‖f t‖ := norm_pos_iff.mpr h0
      simp only [g, real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
      field_simp
  rw [← h_eq]; exact h g hg_meas hg_bd

end ConstrainedDefinitions

section ConstrainedExistence

/-- **State- and endpoint-constrained Filippov–Cesari existence theorem** ([cesari1983]).
Extends `exists_filippov_cesari_optimal_control` with arbitrary closed path constraint `K_state`,
arbitrary closed terminal constraint `K_end`, and merely lower semicontinuous terminal cost `Φ`. -/
@[main_result, cite cesari1983
  "Chapter 9, Section 9.3, Constrained Filippov-Cesari existence theorem"]
theorem exists_constrained_filippov_cesari_optimal_control
    {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    (f : ℝ → E → U → E) (L : ℝ → E → U → ℝ) (Φ : E → ℝ)
    {a b : ℝ} (hab : a < b) (x₀ : E) {K_state K_end : Set E}
    (hK_state : IsClosed K_state) (hK_end : IsClosed K_end)
    {C : ℝ} (hC : 0 ≤ C)
    (hf_cont : Continuous (fun p : (ℝ × E) × U ↦ f p.1.1 p.1.2 p.2))
    (hL_cont : Continuous (fun p : (ℝ × E) × U ↦ L p.1.1 p.1.2 p.2))
    (hΦ_lsc : LowerSemicontinuous Φ)
    (hf_growth : ∀ t ∈ Icc a b, ∀ x u, ‖f t x u‖ ≤ C * (1 + ‖x‖))
    (hL_growth : ∀ t ∈ Icc a b, ∀ x u, |L t x u| ≤ C * (1 + ‖x‖))
    (hQ_conv : ∀ t ∈ Icc a b, ∀ x : E,
      Convex ℝ {q : E × ℝ | ∃ u : U, q.1 = f t x u ∧ L t x u ≤ q.2})
    (hfeas : ∃ (x : ℝ → E) (u : ℝ → U),
      IsConstrainedBolzaAdmissible f a b x₀ K_state K_end univ x u) :
    ∃ (x_opt : ℝ → E) (u_opt : ℝ → U),
      IsConstrainedBolzaAdmissible f a b x₀ K_state K_end univ x_opt u_opt ∧
      ∀ (x : ℝ → E) (u : ℝ → U),
        IsConstrainedBolzaAdmissible f a b x₀ K_state K_end univ x u →
          bolzaCost L Φ a b x_opt u_opt ≤ bolzaCost L Φ a b x u := by
  classical
  let R : ℝ := (‖x₀‖ + 1) * Real.exp (C * (b - a))
  have hR_nn : 0 ≤ R := by positivity
  let M_B : ℝ := C * (1 + R)
  have hMB_nn : 0 ≤ M_B := by positivity
  have hbound_x : ∀ (x : ℝ → E) (u : ℝ → U),
      IsConstrainedBolzaAdmissible f a b x₀ K_state K_end univ x u →
      ∀ t ∈ Icc a b, ‖x t‖ ≤ R := by
    intro x u hadm t ht
    have hx_cont : ContinuousOn x (Icc a b) := by
      simpa only [uIcc_of_le hab.le] using hadm.2.2.2.1.continuousOn
    obtain ⟨Rx, hRx⟩ := (isCompact_Icc.image_of_continuousOn hx_cont.norm).bddAbove
    have hf_int : IntegrableOn (fun s ↦ f s (x s) (u s)) (Icc a b) :=
      integrableOn_comp_cont_meas' hab.le hf_cont hx_cont hadm.1
        (integrableOn_const (C := C * (1 + max Rx 0)) (hs := measure_Icc_lt_top.ne))
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            exact (hf_growth s hs _ _).trans (mul_le_mul_of_nonneg_left
              (add_le_add le_rfl ((hRx ⟨s, hs, rfl⟩).trans (le_max_left _ _))) hC))
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (u := fun s ↦ ‖x s‖ + 1) (k := fun _ ↦ C) (C := ‖x₀‖ + 1)
      (hx_cont.norm.add continuousOn_const)
      (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hC)
      (fun s hs ↦ by
        have hxs : x s = x₀ + ∫ τ in a..s, f τ (x τ) (u τ) := by
          have hfx :=
            (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
              hab.le hf_int).mp ⟨hadm.2.2.2.1, hadm.2.2.2.2.2.2⟩ s hs
          simpa only [hadm.2.2.1] using hfx
        rw [hxs]
        calc ‖x₀ + ∫ τ in a..s, f τ (x τ) (u τ)‖ + 1
            ≤ ‖x₀‖ + 1 + ‖∫ τ in a..s, f τ (x τ) (u τ)‖ := by
                linarith [norm_add_le x₀ (∫ τ in a..s, f τ (x τ) (u τ))]
          _ ≤ ‖x₀‖ + 1 + ∫ τ in a..s, ‖f τ (x τ) (u τ)‖ :=
                add_le_add_right (intervalIntegral.norm_integral_le_integral_norm hs.1) _
          _ ≤ ‖x₀‖ + 1 + ∫ τ in a..s, C * (‖x τ‖ + 1) := by
                refine add_le_add_right (intervalIntegral.integral_mono_ae_restrict hs.1
                  ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
                    (hf_int.mono_set (Icc_subset_Icc_right hs.2)).norm)
                  ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
                    (((hx_cont.norm.add continuousOn_const).const_mul C).mono
                      (Icc_subset_Icc_right hs.2)).integrableOn_Icc) ?_) _
                filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
                rw [add_comm]
                exact hf_growth τ ⟨hτ.1, hτ.2.trans hs.2⟩ (x τ) (u τ))
      t ht
    have hexp : Real.exp (∫ _ in a..t, C) ≤ Real.exp (C * (b - a)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hC)
    have hle := hgr.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    dsimp only [R]; linarith
  have hΦ_bdd : ∃ mΦ : ℝ, ∀ x ∈ closedBall (0 : E) R, mΦ ≤ Φ x := by
    have hK_ne : (closedBall (0 : E) R).Nonempty := ⟨0, mem_closedBall_self hR_nn⟩
    obtain ⟨x_m, _, hx_min⟩ := hΦ_lsc.lowerSemicontinuousOn _ |>.exists_isMinOn
      hK_ne (isCompact_closedBall 0 R)
    exact ⟨Φ x_m, fun x hx ↦ hx_min hx⟩
  obtain ⟨mΦ, hmΦ⟩ := hΦ_bdd
  let costs : Set ℝ := {r | ∃ (x : ℝ → E) (u : ℝ → U),
    IsConstrainedBolzaAdmissible f a b x₀ K_state K_end univ x u ∧ r = bolzaCost L Φ a b x u}
  have hcosts_ne : costs.Nonempty := by
    obtain ⟨x, u, hadm⟩ := hfeas; exact ⟨bolzaCost L Φ a b x u, x, u, hadm, rfl⟩
  have hcosts_bdd : BddBelow costs := by
    refine ⟨mΦ - M_B * (b - a), ?_⟩
    rintro _ ⟨x, u, hadm, rfl⟩
    have hxb : x b ∈ closedBall (0 : E) R := by
      rw [mem_closedBall, dist_zero_right]
      exact hbound_x x u hadm b (right_mem_Icc.mpr hab.le)
    have hL_lb : -M_B * (b - a) ≤ ∫ t in a..b, L t (x t) (u t) := by
      rw [intervalIntegral.integral_of_le hab.le]
      have hx_cont : ContinuousOn x (Icc a b) := by
        simpa only [uIcc_of_le hab.le] using hadm.2.2.2.1.continuousOn
      have hL_bd : ∀ᵐ t ∂volume.restrict (Icc a b), ‖L t (x t) (u t)‖ ≤ M_B := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs]
        exact (hL_growth t ht (x t) (u t)).trans
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hbound_x x u hadm t ht)) hC)
      have hL_int : IntegrableOn (fun t ↦ L t (x t) (u t)) (Icc a b) :=
        integrableOn_comp_cont_meas' hab.le hL_cont hx_cont hadm.1
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) hL_bd
      calc -M_B * (b - a) = ∫ _ in Ioc a b, (-M_B) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab.le]; ring
        _ ≤ ∫ t in Ioc a b, L t (x t) (u t) := by
            refine integral_mono_ae (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              (hL_int.mono_set Ioc_subset_Icc_self) ?_
            filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hL_bd]
              with t ht
            rw [Real.norm_eq_abs] at ht; linarith [(abs_le.mp ht).1]
    change mΦ - M_B * (b - a) ≤ Φ (x b) + ∫ t in a..b, L t (x t) (u t)
    linarith [hmΦ (x b) hxb]
  let J_star : ℝ := sInf costs
  have hmin_seq : ∀ n : ℕ, ∃ (x : ℝ → E) (u : ℝ → U),
      IsConstrainedBolzaAdmissible f a b x₀ K_state K_end univ x u ∧
      bolzaCost L Φ a b x u ≤ J_star + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : J_star < J_star + 1 / ((n : ℝ) + 1) := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨r, ⟨x, u, hadm, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hcosts_ne hlt
    exact ⟨x, u, hadm, hr.le⟩
  choose xn un h_adm h_cost using hmin_seq
  have hxn_cont : ∀ n, ContinuousOn (xn n) (Icc a b) := fun n ↦ by
    simpa only [uIcc_of_le hab.le] using (h_adm n).2.2.2.1.continuousOn
  have hxn_bd : ∀ n, ∀ t ∈ Icc a b, ‖xn n t‖ ≤ R := fun n ↦ hbound_x (xn n) (un n) (h_adm n)
  let vn : ℕ → ℝ → E := fun n t ↦ f t (xn n t) (un n t)
  let ln : ℕ → ℝ → ℝ := fun n t ↦ L t (xn n t) (un n t)
  have hvn_bd : ∀ n, ∀ᵐ t ∂volume.restrict (Icc a b), ‖vn n t‖ ≤ M_B := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hf_growth t ht (xn n t) (un n t)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hxn_bd n t ht)) hC)
  have hln_bd : ∀ n, ∀ᵐ t ∂volume.restrict (Icc a b), ‖ln n t‖ ≤ M_B := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]
    exact (hL_growth t ht (xn n t) (un n t)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hxn_bd n t ht)) hC)
  have hvn_int : ∀ n, IntegrableOn (vn n) (Icc a b) := fun n ↦
    integrableOn_comp_cont_meas' hab.le hf_cont (hxn_cont n) (h_adm n).1
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) (hvn_bd n)
  have hln_int : ∀ n, IntegrableOn (ln n) (Icc a b) := fun n ↦
    integrableOn_comp_cont_meas' hab.le hL_cont (hxn_cont n) (h_adm n).1
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) (hln_bd n)
  have hxn_lip : ∀ n, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖xn n t - xn n s‖ ≤ M_B * |t - s| := by
    intro n s hs t ht
    have hx_inteq :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hab.le (hvn_int n)).mp ⟨(h_adm n).2.2.2.1, (h_adm n).2.2.2.2.2.2⟩
    have h_eq : xn n t - xn n s = ∫ τ in s..t, vn n τ := by
      rw [hx_inteq t ht, hx_inteq s hs, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            ((hvn_int n).mono_set (Icc_subset_Icc_right ht.2)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
            ((hvn_int n).mono_set (Icc_subset_Icc_right hs.2)))]
    rw [h_eq]
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hvn_bd n)] with τ hτ hmem
    exact hτ (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht) hmem)
  -- Arzelà–Ascoli on `Icc a b`
  let curves : ℕ → C(Icc a b, E) := fun n ↦
    ⟨fun t ↦ xn n t.1, continuousOn_iff_continuous_domRestrict.mp (hxn_cont n)⟩
  have h_equi : Equicontinuous (fun n ↦ (curves n : Icc a b → E)) := by
    intro t
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (M_B + 1), by positivity, fun s hs n ↦ ?_⟩
    have h1 := hxn_lip n t.1 t.2 s.1 s.2
    have h2 : |s.1 - t.1| < ε / (M_B + 1) := by simpa [Subtype.dist_eq, Real.dist_eq] using hs
    rw [dist_eq_norm]
    calc ‖xn n t.1 - xn n s.1‖ = ‖xn n s.1 - xn n t.1‖ := norm_sub_rev _ _
      _ ≤ M_B * |s.1 - t.1| := h1
      _ ≤ M_B * (ε / (M_B + 1)) := mul_le_mul_of_nonneg_left h2.le hMB_nn
      _ < (M_B + 1) * (ε / (M_B + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := by field_simp
  have h_mem_cb : ∀ n (t : Icc a b), curves n t ∈ closedBall (0 : E) R := fun n t ↦ by
    rw [mem_closedBall, dist_zero_right]; exact hxn_bd n t.1 t.2
  obtain ⟨xC, _, φ₁, hφ₁, hx_unif⟩ :=
    (ContinuousMap.isCompact_closure_range_of_equicontinuous
      (isCompact_closedBall (0 : E) R) h_equi h_mem_cb).tendsto_subseq
      (fun n ↦ subset_closure ⟨n, rfl⟩)
  let x_star : ℝ → E := fun t ↦ xC (projIcc a b hab.le t)
  have hx_star_unif : ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ t ∈ Icc a b, ‖xn (φ₁ j) t - x_star t‖ ≤ ε := by
    intro ε hε
    have hu := Metric.tendstoUniformly_iff.mp
      (ContinuousMap.tendsto_iff_tendstoUniformly.mp hx_unif) ε hε
    rw [Filter.eventually_atTop] at hu
    obtain ⟨N, hN⟩ := hu
    refine ⟨N, fun j hj t ht ↦ ?_⟩
    have := hN j hj ⟨t, ht⟩
    rw [dist_eq_norm, norm_sub_rev] at this
    dsimp only [x_star]
    rw [projIcc_of_mem hab.le ht]
    exact le_of_lt this
  have hx_star_a : x_star a = x₀ := by
    have hlim : Tendsto (fun j ↦ xn (φ₁ j) a) atTop (𝓝 (x_star a)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := hx_star_unif (ε / 2) (half_pos hε)
      refine ⟨N, fun j hj ↦ lt_of_le_of_lt
        (by rw [dist_eq_norm]; exact hN j hj a (left_mem_Icc.mpr hab.le))
        (half_lt_self hε)⟩
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun j ↦ ((h_adm (φ₁ j)).2.2.1).symm)
  have hx_star_K : ∀ t ∈ Icc a b, x_star t ∈ K_state := fun t ht ↦ by
    have hlim : Tendsto (fun j ↦ xn (φ₁ j) t) atTop (𝓝 (x_star t)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := hx_star_unif (ε / 2) (half_pos hε)
      refine ⟨N, fun j hj ↦ lt_of_le_of_lt (by rw [dist_eq_norm]; exact hN j hj t ht)
        (half_lt_self hε)⟩
    exact hK_state.mem_of_tendsto hlim (Eventually.of_forall fun j ↦ (h_adm (φ₁ j)).2.2.2.2.1 t ht)
  have hx_star_end : x_star b ∈ K_end := by
    have hlim : Tendsto (fun j ↦ xn (φ₁ j) b) atTop (𝓝 (x_star b)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := hx_star_unif (ε / 2) (half_pos hε)
      refine ⟨N, fun j hj ↦ lt_of_le_of_lt
        (by rw [dist_eq_norm]; exact hN j hj b (right_mem_Icc.mpr hab.le))
        (half_lt_self hε)⟩
    exact hK_end.mem_of_tendsto hlim (Eventually.of_forall fun j ↦ (h_adm (φ₁ j)).2.2.2.2.2.1)
  have hx_star_lip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖x_star t - x_star s‖ ≤ M_B * |t - s| := by
    intro s hs t ht
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hx_star_unif (ε / 2) (half_pos hε)
    have h1 := hN N le_rfl t ht
    have h2 := hN N le_rfl s hs
    have h3 := hxn_lip (φ₁ N) s hs t ht
    calc ‖x_star t - x_star s‖
        ≤ ‖x_star t - xn (φ₁ N) t‖ + ‖xn (φ₁ N) t - xn (φ₁ N) s‖ + ‖xn (φ₁ N) s - x_star s‖ := by
          calc ‖x_star t - x_star s‖
              = ‖(x_star t - xn (φ₁ N) t) + (xn (φ₁ N) t - xn (φ₁ N) s) +
                  (xn (φ₁ N) s - x_star s)‖ := by abel_nf
            _ ≤ ‖(x_star t - xn (φ₁ N) t) + (xn (φ₁ N) t - xn (φ₁ N) s)‖ +
                  ‖xn (φ₁ N) s - x_star s‖ := norm_add_le _ _
            _ ≤ _ := add_le_add_left (norm_add_le _ _) _
      _ ≤ M_B * |t - s| + ε := by rw [norm_sub_rev (x_star t)]; linarith
  have hx_star_ac : AbsolutelyContinuousOnInterval x_star a b :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨M_B, hMB_nn⟩) fun s hs t ht ↦ by
      rw [uIcc_of_le hab.le] at hs ht
      rw [dist_eq_norm, Real.dist_eq, norm_sub_rev, abs_sub_comm]
      exact hx_star_lip s hs t ht).absolutelyContinuousOnInterval
  -- Weak `L¹` convergence of `vn` in `E` and `ln` in `ℝ` (two sequential extractions)
  obtain ⟨w_star, φ₂, hφ₂, hw_int, hw_bd, hw_weak⟩ :=
    ODE.exists_subseq_weakL1_hilbert hab.le (m := fun _ ↦ M_B)
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hMB_nn)
      (fun n ↦ (hvn_int (φ₁ n)).aestronglyMeasurable)
      (fun n ↦ hvn_bd (φ₁ n))
  obtain ⟨l_star, φ₃, hφ₃, hl_int, hl_bd, hl_weak⟩ :=
    ODE.exists_subseq_weakL1_hilbert hab.le (m := fun _ ↦ M_B)
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hMB_nn)
      (fun n ↦ (hln_int (φ₁ (φ₂ n))).aestronglyMeasurable)
      (fun n ↦ hln_bd (φ₁ (φ₂ n)))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃
  have hφ : StrictMono φ := hφ₁.comp (hφ₂.comp hφ₃)
  have hw_weak' : ∀ (g : ℝ → E), AEStronglyMeasurable g (volume.restrict (Icc a b)) →
      (∃ C_g : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), ‖g t‖ ≤ C_g) →
      Tendsto (fun j ↦ ∫ t in a..b, ⟪g t, vn (φ j) t⟫) atTop
        (𝓝 (∫ t in a..b, ⟪g t, w_star t⟫)) := fun g hg hC_g ↦
    (hw_weak g hg hC_g).comp hφ₃.tendsto_atTop
  have hl_weak' : ∀ (g : ℝ → ℝ), AEStronglyMeasurable g (volume.restrict (Icc a b)) →
      (∃ C_g : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), ‖g t‖ ≤ C_g) →
      Tendsto (fun j ↦ ∫ t in a..b, g t * ln (φ j) t) atTop
        (𝓝 (∫ t in a..b, g t * l_star t)) := fun g hg hC_g ↦ by
    simpa only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_comm, φ,
      Function.comp_apply] using hl_weak g hg hC_g
  have hx_star_int : ∀ t ∈ Icc a b, x_star t = x₀ + ∫ s in a..t, w_star s := by
    intro t ht
    refine sub_eq_zero.mp (ext_inner_left ℝ fun e ↦ ?_)
    rw [inner_zero_right]
    have h_lhs : Tendsto (fun j ↦ ⟪e, xn (φ j) t - x₀⟫) atTop (𝓝 ⟪e, x_star t - x₀⟫) := by
      refine tendsto_const_nhds.inner ?_
      rw [Metric.tendsto_atTop]; intro η hη
      obtain ⟨N, hN⟩ := hx_star_unif (η / 2) (half_pos hη)
      refine ⟨N, fun j hj ↦ ?_⟩
      rw [dist_eq_norm, show xn (φ j) t - x₀ - (x_star t - x₀) = xn (φ j) t - x_star t by abel]
      exact lt_of_le_of_lt
        (hN (φ₂ (φ₃ j)) (hj.trans ((hφ₃.id_le j).trans (hφ₂.id_le (φ₃ j)))) t ht)
        (half_lt_self hη)
    have h_eq_j : ∀ j, ⟪e, xn (φ j) t - x₀⟫ =
        ∫ s in a..b, ⟪((Icc a t).indicator fun _ ↦ e) s, vn (φ j) s⟫ := by
      intro j
      have hxt : xn (φ j) t - x₀ = ∫ s in a..t, vn (φ j) s := by
        have h1 := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
          hab.le (hvn_int (φ j))).mp ⟨(h_adm (φ j)).2.2.2.1, (h_adm (φ j)).2.2.2.2.2.2⟩ t ht
        rw [(h_adm (φ j)).2.2.1] at h1
        rw [h1]; abel
      rw [hxt, ← innerSL_apply_apply ℝ e (∫ s in a..t, vn (φ j) s),
        ← ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ e)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            ((hvn_int (φ j)).mono_set (Icc_subset_Icc_right ht.2)))]
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hab.le,
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
      rw [show (fun s ↦ ⟪((Icc a t).indicator fun _ ↦ e) s, vn (φ j) s⟫) =
          (Icc a t).indicator (fun s ↦ ⟪e, vn (φ j) s⟫) by
        ext s; by_cases hs : s ∈ Icc a t <;> simp [hs]]
      rw [integral_indicator measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc_right ht.2)]
      rfl
    have h_rhs := hw_weak' ((Icc a t).indicator fun _ ↦ e)
      (aestronglyMeasurable_const.indicator measurableSet_Icc)
      ⟨‖e‖, Eventually.of_forall fun s ↦ by by_cases hs : s ∈ Icc a t <;> simp [hs]⟩
    have h_rhs_eq : ∫ s in a..b, ⟪((Icc a t).indicator fun _ ↦ e) s, w_star s⟫ =
        ⟪e, ∫ s in a..t, w_star s⟫ := by
      rw [← innerSL_apply_apply ℝ e (∫ s in a..t, w_star s),
        ← ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ e)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            (hw_int.mono_set (Icc_subset_Icc_right ht.2)))]
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hab.le,
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
      rw [show (fun s ↦ ⟪((Icc a t).indicator fun _ ↦ e) s, w_star s⟫) =
          (Icc a t).indicator (fun s ↦ ⟪e, w_star s⟫) by
        ext s; by_cases hs : s ∈ Icc a t <;> simp [hs]]
      rw [integral_indicator measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc_right ht.2)]
      rfl
    have h_eq' : ⟪e, x_star t - x₀⟫ = ⟪e, ∫ s in a..t, w_star s⟫ :=
      tendsto_nhds_unique (h_lhs.congr h_eq_j) (h_rhs_eq ▸ h_rhs)
    have : ⟪e, x_star t - (x₀ + ∫ s in a..t, w_star s)⟫ =
        ⟪e, x_star t - x₀⟫ - ⟪e, ∫ s in a..t, w_star s⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    linarith
  have hx_star_der : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x_star (w_star t) t := by
    have h_ii : IntervalIntegrable w_star volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hw_int
    have h_ne_ab : ∀ᵐ t : ℝ, t ≠ a ∧ t ≠ b :=
      ((show ∀ᵐ t : ℝ, t ≠ a by simp [ae_iff]).and (show ∀ᵐ t : ℝ, t ≠ b by simp [ae_iff]))
    filter_upwards [ae_restrict_of_ae h_ii.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae h_ne_ab] with t hd ht hne
    have h_eq_ev : x_star =ᶠ[𝓝 t] fun s ↦ x₀ + ∫ τ in a..s, w_star τ := by
      have hioo : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩
      filter_upwards [isOpen_Ioo.mem_nhds hioo] with s hs
      exact hx_star_int s ⟨hs.1.le, hs.2.le⟩
    exact ((hd (uIcc_of_le hab.le ▸ ht) a left_mem_uIcc).const_add x₀).congr_of_eventuallyEq
      h_eq_ev
  -- Cost lower bound
  have hL_lim : Tendsto (fun j ↦ ∫ t in a..b, ln (φ j) t) atTop (𝓝 (∫ t in a..b, l_star t)) := by
    simpa using hl_weak' (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
      ⟨1, Eventually.of_forall fun _ ↦ by simp⟩
  have hcost_star : Φ (x_star b) + ∫ t in a..b, l_star t ≤ J_star := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hL_lim) (ε / 3) (by positivity)
    have hN₂_ev : ∀ᶠ j in atTop, Φ (x_star b) - ε / 3 ≤ Φ (xn (φ j) b) := by
      have := hΦ_lsc.lowerSemicontinuousAt (x_star b) _
        (by linarith : Φ (x_star b) - ε / 3 < Φ (x_star b))
      have hxb_lim : Tendsto (fun j ↦ xn (φ j) b) atTop (𝓝 (x_star b)) := by
        rw [Metric.tendsto_atTop]; intro η hη
        obtain ⟨N, hN⟩ := hx_star_unif (η / 2) (half_pos hη)
        refine ⟨N, fun j hj ↦ lt_of_le_of_lt (by
          rw [dist_eq_norm]
          exact hN (φ₂ (φ₃ j)) (hj.trans ((hφ₃.id_le j).trans (hφ₂.id_le (φ₃ j)))) b
            (right_mem_Icc.mpr hab.le))
          (half_lt_self hη)⟩
      exact (hxb_lim.eventually this).mono fun _ h ↦ h.le
    obtain ⟨N₃, hN₃⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hN₂_ev
    let j := max N₁ (max N₂ N₃)
    have hj1 : |(∫ t in a..b, ln (φ j) t) - ∫ t in a..b, l_star t| < ε / 3 := by
      have h := hN₁ j (le_max_left _ _)
      rw [Real.dist_eq] at h
      exact h
    have hj2 : Φ (x_star b) - ε / 3 ≤ Φ (xn (φ j) b) :=
      hN₂ j ((le_max_left _ _).trans (le_max_right _ _))
    have hj3 : 1 / ((φ j : ℝ) + 1) ≤ ε / 3 := by
      have : (N₃ : ℝ) ≤ (φ j : ℝ) := by
        exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans (hφ.id_le j)
      exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hN₃.le
    have hcj : Φ (xn (φ j) b) + ∫ t in a..b, ln (φ j) t ≤ J_star + 1 / ((φ j : ℝ) + 1) := by
      have h := h_cost (φ j); exact h
    linarith [(abs_lt.mp hj1).1, hj2, hj3, hcj]
  -- Pointwise epigraph membership `(w_star t, l_star t) ∈ Q(t, x_star t)` a.e.
  let Q : ℝ → E → Set (E × ℝ) := fun t x ↦ {q : E × ℝ | ∃ u : U, q.1 = f t x u ∧ L t x u ≤ q.2}
  let q_star : ℝ → E × ℝ := fun t ↦ (w_star t, l_star t)
  have hq_int : IntegrableOn q_star (Icc a b) := hw_int.prodMk hl_int
  have hQ_closed : ∀ t x, IsClosed (Q t x) := fun t x ↦ by
    rw [← isSeqClosed_iff_isClosed]
    intro seq q hseq hlim
    choose useq hfu hLu using hseq
    obtain ⟨u, _, ψ, hψ, hu_lim⟩ := isCompact_univ.tendsto_subseq (fun k ↦ mem_univ (useq k))
    have hf_lim : Tendsto (fun j ↦ f t x (useq (ψ j))) atTop (𝓝 (f t x u)) :=
      ((hf_cont.comp ((continuous_const (y := (t, x))).prodMk continuous_id)).tendsto u).comp
        hu_lim
    have hL_lim' : Tendsto (fun j ↦ L t x (useq (ψ j))) atTop (𝓝 (L t x u)) :=
      ((hL_cont.comp ((continuous_const (y := (t, x))).prodMk continuous_id)).tendsto u).comp
        hu_lim
    exact ⟨u,
      tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp (hlim.comp hψ.tendsto_atTop))
        (hf_lim.congr fun j ↦ (hfu (ψ j)).symm),
      le_of_tendsto_of_tendsto hL_lim'
        (continuous_snd.continuousAt.tendsto.comp (hlim.comp hψ.tendsto_atTop))
        (Eventually.of_forall fun j ↦ hLu (ψ j))⟩
  have hQ_mem : ∀ᵐ t ∂volume.restrict (Icc a b), q_star t ∈ Q t (x_star t) := by
    obtain ⟨D, hD_cnt, hD_dense⟩ :=
      TopologicalSpace.exists_countable_dense (StrongDual ℝ (E × ℝ))
    let D' : Set (StrongDual ℝ (E × ℝ)) := {p ∈ D | 0 ≤ -p (0, 1)}
    have hD'_cnt : D'.Countable := hD_cnt.mono inter_subset_left
    have h_sep : ∀ p ∈ D', ∀ᵐ t ∂volume.restrict (Icc a b),
        p (q_star t) ≤ sSup ((fun u : U ↦ p (f t (x_star t) u, L t (x_star t) u)) '' univ) := by
      intro p hp
      let σ : ℝ → E → ℝ := fun t x ↦ sSup ((fun u : U ↦ p (f t x u, L t x u)) '' univ)
      have hK_prod : IsCompact ((Icc a b ×ˢ closedBall (0 : E) R) ×ˢ (univ : Set U)) :=
        (isCompact_Icc.prod (isCompact_closedBall 0 R)).prod isCompact_univ
      have hφ_cont : Continuous (fun z : (ℝ × E) × U ↦ p (f z.1.1 z.1.2 z.2, L z.1.1 z.1.2 z.2)) :=
        p.continuous.comp (hf_cont.prodMk hL_cont)
      have hφ_unif := hK_prod.uniformContinuousOn_of_continuous hφ_cont.continuousOn
      have hσ_le_step : ∀ ε > 0, ∀ᵐ t ∂volume.restrict (Icc a b),
          p (q_star t) ≤ σ t (x_star t) + ε := by
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hφ_unif ε hε
        obtain ⟨N, hN⟩ := hx_star_unif (δ / 2) (half_pos hδ_pos)
        rw [ae_iff]
        by_contra hpos
        let A : Set ℝ := {t : ℝ | σ t (x_star t) + ε < p (q_star t)}
        have hσ_cont : ContinuousOn (fun t ↦ σ t (x_star t)) (Icc a b) := by
          rw [Metric.continuousOn_iff]; intro t ht η hη
          obtain ⟨δ', hδ'_pos, hδ'⟩ :=
            Metric.uniformContinuousOn_iff.mp hφ_unif (η / 2) (half_pos hη)
          have hxc : ContinuousOn x_star (Icc a b) := by
            simpa only [uIcc_of_le hab.le] using hx_star_ac.continuousOn
          obtain ⟨δ'', hδ''_pos, hδ''⟩ := Metric.continuousOn_iff.mp hxc t ht δ' hδ'_pos
          refine ⟨min δ' δ'', lt_min hδ'_pos hδ''_pos, fun s hs hst ↦ ?_⟩
          have hxt_bd : x_star t ∈ closedBall (0 : E) R := by
            rw [mem_closedBall, dist_zero_right]
            by_contra hgt; push Not at hgt
            obtain ⟨M, hM⟩ := hx_star_unif ((‖x_star t‖ - R) / 2) (by linarith)
            have h1 := hM M le_rfl t ht
            have h2 := hxn_bd (φ₁ M) t ht
            have h3 := norm_sub_norm_le (x_star t) (xn (φ₁ M) t)
            rw [norm_sub_rev] at h1; linarith
          have hxs_bd' : x_star s ∈ closedBall (0 : E) R := by
            rw [mem_closedBall, dist_zero_right]
            by_contra hgt; push Not at hgt
            obtain ⟨M, hM⟩ := hx_star_unif ((‖x_star s‖ - R) / 2) (by linarith)
            have h1 := hM M le_rfl s hs
            have h2 := hxn_bd (φ₁ M) s hs
            have h3 := norm_sub_norm_le (x_star s) (xn (φ₁ M) s)
            rw [norm_sub_rev] at h1; linarith
          have hpt_u : ∀ u : U, |p (f s (x_star s) u, L s (x_star s) u) -
              p (f t (x_star t) u, L t (x_star t) u)| < η / 2 := fun u ↦ by
            have hd_pair : dist ((s, x_star s), u) ((t, x_star t), u) < δ' := by
              rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_lt_iff]
              exact ⟨max_lt (lt_of_lt_of_le hst (min_le_left _ _))
                (hδ'' s hs (lt_of_lt_of_le hst (min_le_right _ _))), hδ'_pos⟩
            exact hδ' _ ⟨⟨hs, hxs_bd'⟩, mem_univ u⟩ _ ⟨⟨ht, hxt_bd⟩, mem_univ u⟩ hd_pair
          have hba_s : BddAbove ((fun u : U ↦ p (f s (x_star s) u, L s (x_star s) u)) '' univ) :=
            (isCompact_univ.image (hφ_cont.comp
              ((continuous_const (y := (s, x_star s))).prodMk continuous_id))).bddAbove
          have hba_t : BddAbove ((fun u : U ↦ p (f t (x_star t) u, L t (x_star t) u)) '' univ) :=
            (isCompact_univ.image (hφ_cont.comp
              ((continuous_const (y := (t, x_star t))).prodMk continuous_id))).bddAbove
          rw [Real.dist_eq, abs_lt]; constructor
          · have h1 : σ t (x_star t) ≤ σ s (x_star s) + η / 2 :=
              csSup_le (univ_nonempty.image _) (by
                rintro _ ⟨u, _, rfl⟩
                have := (abs_lt.mp (hpt_u u)).1
                have := le_csSup hba_s ⟨u, mem_univ u, rfl⟩; linarith)
            linarith
          · have h1 : σ s (x_star s) ≤ σ t (x_star t) + η / 2 :=
              csSup_le (univ_nonempty.image _) (by
                rintro _ ⟨u, _, rfl⟩
                have := (abs_lt.mp (hpt_u u)).2
                have := le_csSup hba_t ⟨u, mem_univ u, rfl⟩; linarith)
            linarith
        have hA_meas : NullMeasurableSet A (volume.restrict (Icc a b)) :=
          nullMeasurableSet_lt
            ((hσ_cont.aestronglyMeasurable measurableSet_Icc).aemeasurable.add
              aemeasurable_const)
            (p.continuous.comp_aestronglyMeasurable hq_int.aestronglyMeasurable).aemeasurable
        let μ : Measure ℝ := volume.restrict (Icc a b)
        let p₁ : StrongDual ℝ E := p.comp (ContinuousLinearMap.inl ℝ E ℝ)
        let β : ℝ := p (0, 1)
        have hp_split : ∀ (v : E) (r : ℝ), p (v, r) = p₁ v + β * r := fun v r ↦ by
          have : (v, r) = (v, (0 : ℝ)) + r • ((0 : E), (1 : ℝ)) := by simp
          rw [this, map_add, map_smul, smul_eq_mul, mul_comm]; rfl
        let z₁ : E := (InnerProductSpace.toDual ℝ E).symm p₁
        have hp₁_eq : ∀ v : E, p₁ v = ⟪z₁, v⟫ := fun v ↦ by
          have := (InnerProductSpace.toDual ℝ E).apply_symm_apply p₁
          rw [show ⟪z₁, v⟫ = (InnerProductSpace.toDual ℝ E z₁) v from rfl]
          exact (congrArg (fun f : StrongDual ℝ E ↦ f v) this).symm
        have ht_lim₁ := hw_weak' (A.indicator fun _ ↦ z₁)
          (aestronglyMeasurable_const.indicator₀ hA_meas)
          ⟨‖z₁‖, Eventually.of_forall fun t ↦ by by_cases ht : t ∈ A <;> simp [ht]⟩
        have ht_lim₂ := hl_weak' (A.indicator fun _ ↦ β)
          (aestronglyMeasurable_const.indicator₀ hA_meas)
          ⟨|β|, Eventually.of_forall fun t ↦ by by_cases ht : t ∈ A <;> simp [ht]⟩
        have h_lim' : Tendsto (fun j ↦ ∫ t in A, p (vn (φ j) t, ln (φ j) t) ∂μ) atTop
            (𝓝 (∫ t in A, p (q_star t) ∂μ)) := by
          have hsum := ht_lim₁.add ht_lim₂
          refine (hsum.congr fun j ↦ ?_).trans_eq ?_
          · rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
              ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
            have h1 : (fun t ↦ ⟪(A.indicator fun _ ↦ z₁) t, vn (φ j) t⟫) =
                A.indicator (fun t ↦ p₁ (vn (φ j) t)) := by
              ext t; by_cases ht : t ∈ A <;> simp [ht, hp₁_eq]
            have h2 : (fun t ↦ (A.indicator fun _ ↦ β) t * ln (φ j) t) =
                A.indicator (fun t ↦ β * ln (φ j) t) := by
              ext t; by_cases ht : t ∈ A <;> simp [ht]
            rw [h1, h2, integral_indicator₀ hA_meas, integral_indicator₀ hA_meas,
              ← integral_add
                ((p₁.integrable_comp (hvn_int (φ j))).mono_measure Measure.restrict_le_self)
                (((hln_int (φ j)).const_mul β).mono_measure Measure.restrict_le_self)]
            exact integral_congr_ae (Eventually.of_forall fun t ↦ (hp_split _ _).symm)
          · rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
              ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
            have h1 : (fun t ↦ ⟪(A.indicator fun _ ↦ z₁) t, w_star t⟫) =
                A.indicator (fun t ↦ p₁ (w_star t)) := by
              ext t; by_cases ht : t ∈ A <;> simp [ht, hp₁_eq]
            have h2 : (fun t ↦ (A.indicator fun _ ↦ β) t * l_star t) =
                A.indicator (fun t ↦ β * l_star t) := by
              ext t; by_cases ht : t ∈ A <;> simp [ht]
            rw [h1, h2, integral_indicator₀ hA_meas, integral_indicator₀ hA_meas,
              ← integral_add
                ((p₁.integrable_comp hw_int).mono_measure Measure.restrict_le_self)
                ((hl_int.const_mul β).mono_measure Measure.restrict_le_self)]
            congr 1
            exact integral_congr_ae (Eventually.of_forall fun t ↦ (hp_split _ _).symm)
        have hσ_int : Integrable (fun t ↦ σ t (x_star t) + ε) μ :=
          (hσ_cont.integrableOn_Icc).add (integrableOn_const (hs := measure_Icc_lt_top.ne))
        have h_upper : ∀ᶠ j in atTop, ∫ t in A, p (vn (φ j) t, ln (φ j) t) ∂μ ≤
            ∫ t in A, (σ t (x_star t) + ε) ∂μ := by
          filter_upwards [eventually_ge_atTop N] with j hj
          have hq_j_int : Integrable (fun t ↦ p (vn (φ j) t, ln (φ j) t)) μ :=
            p.integrable_comp ((hvn_int (φ j)).prodMk (hln_int (φ j)))
          refine integral_mono_ae
            (hq_j_int.mono_measure Measure.restrict_le_self)
            (hσ_int.mono_measure Measure.restrict_le_self) ?_
          filter_upwards [Measure.restrict_le_self.absolutelyContinuous
            (ae_restrict_mem measurableSet_Icc)] with t ht
          have hxt_bd : x_star t ∈ closedBall (0 : E) R := by
            rw [mem_closedBall, dist_zero_right]
            by_contra hgt; push Not at hgt
            obtain ⟨M, hM⟩ := hx_star_unif ((‖x_star t‖ - R) / 2) (by linarith)
            have h1 := hM M le_rfl t ht; have h2 := hxn_bd (φ₁ M) t ht
            have h3 := norm_sub_norm_le (x_star t) (xn (φ₁ M) t)
            rw [norm_sub_rev] at h1; linarith
          have hxn_bd_t : xn (φ j) t ∈ closedBall (0 : E) R := by
            rw [mem_closedBall, dist_zero_right]; exact hxn_bd (φ j) t ht
          have hd_pair : dist ((t, xn (φ j) t), un (φ j) t) ((t, x_star t), un (φ j) t) < δ := by
            rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_lt_iff]
            exact ⟨max_lt hδ_pos (lt_of_le_of_lt
              (by rw [dist_eq_norm]
                  exact hN (φ₂ (φ₃ j))
                    (hj.trans ((hφ₃.id_le j).trans (hφ₂.id_le (φ₃ j)))) t ht)
              (half_lt_self hδ_pos)), hδ_pos⟩
          have hclose := hδ _ ⟨⟨ht, hxn_bd_t⟩, mem_univ _⟩ _ ⟨⟨ht, hxt_bd⟩, mem_univ _⟩ hd_pair
          have hba_t : BddAbove ((fun u : U ↦ p (f t (x_star t) u, L t (x_star t) u)) '' univ) :=
            (isCompact_univ.image (hφ_cont.comp
              ((continuous_const (y := (t, x_star t))).prodMk continuous_id))).bddAbove
          have hle_s := le_csSup hba_t ⟨un (φ j) t, mem_univ _, rfl⟩
          have := (abs_lt.mp hclose).2
          linarith
        have h_le : ∫ t in A, p (q_star t) ∂μ ≤ ∫ t in A, (σ t (x_star t) + ε) ∂μ :=
          le_of_tendsto h_lim' h_upper
        have h_strict : ∫ t in A, (σ t (x_star t) + ε) ∂μ < ∫ t in A, p (q_star t) ∂μ := by
          have hpq_int : Integrable (fun t ↦ p (q_star t)) μ := p.integrable_comp hq_int
          have h_pos : 0 < ∫ t in A, (p (q_star t) - (σ t (x_star t) + ε)) ∂μ := by
            rw [integral_pos_iff_support_of_nonneg_ae]
            · have hsupp : Function.support
                  (fun t ↦ p (q_star t) - (σ t (x_star t) + ε)) ∩ A = A := by
                ext t; simp only [mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero]
                exact ⟨fun h ↦ h.2, fun ht ↦ ⟨ne_of_gt ht, ht⟩⟩
              have hsup_nm : NullMeasurableSet
                  (Function.support (fun t ↦ p (q_star t) - (σ t (x_star t) + ε))) μ :=
                (hpq_int.aestronglyMeasurable.sub
                  hσ_int.aestronglyMeasurable).aemeasurable.nullMeasurable
                  (isOpen_ne_fun continuous_id continuous_const).measurableSet
              rw [Measure.restrict_apply₀
                (hsup_nm.mono_ac Measure.restrict_le_self.absolutelyContinuous), hsupp]
              exact pos_iff_ne_zero.mpr (by
                have hA_eq : μ A = μ {a | ¬p (q_star a) ≤ σ a (x_star a) + ε} := by
                  congr 1; ext t; simp [A, not_le]
                rwa [hA_eq])
            · filter_upwards [ae_restrict_mem₀ hA_meas] with t ht
              exact sub_nonneg.mpr (le_of_lt ht)
            · exact (hpq_int.sub hσ_int).mono_measure Measure.restrict_le_self
          rw [integral_sub
            (hpq_int.mono_measure Measure.restrict_le_self)
            (hσ_int.mono_measure Measure.restrict_le_self)] at h_pos
          linarith
        linarith
      filter_upwards [ae_all_iff.mpr fun m : ℕ ↦ hσ_le_step (1 / ((m : ℝ) + 1)) (by positivity)]
        with t ht
      exact le_of_forall_pos_le_add fun ε hε ↦ by
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        linarith [ht m]
    have h_all : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ p ∈ D',
        p (q_star t) ≤ sSup ((fun u : U ↦ p (f t (x_star t) u, L t (x_star t) u)) '' univ) :=
      (ae_ball_iff hD'_cnt).mpr h_sep
    filter_upwards [h_all, ae_restrict_mem measurableSet_Icc] with t ht htIcc
    by_contra hnot
    obtain ⟨p₀, s₀, hsep_Q, hsep_q⟩ :=
      geometric_hahn_banach_closed_point (hQ_conv t htIcc (x_star t)) (hQ_closed t (x_star t)) hnot
    have hβ_nn : 0 ≤ -p₀ (0, 1) := by
      by_contra hneg; push Not at hneg
      have hpos : 0 < p₀ (0, 1) := by linarith
      let u₀ := Classical.arbitrary U
      let M_r : ℝ := max 0 ((s₀ - p₀ (f t (x_star t) u₀, L t (x_star t) u₀)) / p₀ (0, 1) + 1)
      have hmem_Q : (f t (x_star t) u₀, L t (x_star t) u₀ + M_r) ∈ Q t (x_star t) :=
        ⟨u₀, rfl, by
          linarith [le_max_left (0 : ℝ)
            ((s₀ - p₀ (f t (x_star t) u₀, L t (x_star t) u₀)) / p₀ (0, 1) + 1)]⟩
      have hlt := hsep_Q _ hmem_Q
      have hlin : p₀ (f t (x_star t) u₀, L t (x_star t) u₀ + M_r) =
          p₀ (f t (x_star t) u₀, L t (x_star t) u₀) + M_r * p₀ (0, 1) := by
        rw [show (f t (x_star t) u₀, L t (x_star t) u₀ + M_r) =
          (f t (x_star t) u₀, L t (x_star t) u₀) + M_r • ((0 : E), (1 : ℝ)) by simp,
          map_add, map_smul, smul_eq_mul]
      rw [hlin] at hlt
      have hmr : (s₀ - p₀ (f t (x_star t) u₀, L t (x_star t) u₀)) / p₀ (0, 1) + 1 ≤ M_r :=
        le_max_right _ _
      have := mul_le_mul_of_nonneg_right hmr hpos.le
      rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at this
      linarith
    have hxt_bd : ‖x_star t‖ ≤ R := by
      by_contra hgt; push Not at hgt
      obtain ⟨M, hM⟩ := hx_star_unif ((‖x_star t‖ - R) / 2) (by linarith)
      have h1 := hM M le_rfl t htIcc; have h2 := hxn_bd (φ₁ M) t htIcc
      have h3 := norm_sub_norm_le (x_star t) (xn (φ₁ M) t)
      rw [norm_sub_rev] at h1; linarith
    have h_u_bd : ∀ u : U, ‖(f t (x_star t) u, L t (x_star t) u)‖ ≤ M_B := fun u ↦ by
      rw [Prod.norm_def, max_le_iff]
      exact ⟨(hf_growth t htIcc _ u).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hxt_bd) hC),
        (Real.norm_eq_abs _).le.trans ((hL_growth t htIcc _ u).trans
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hxt_bd) hC))⟩
    let η : ℝ := (p₀ (q_star t) - s₀) / 4
    have hη : 0 < η := by positivity
    let δ_p : ℝ := min η (η / (M_B + 1))
    have hδp : 0 < δ_p := lt_min hη (by positivity)
    let p₁ : StrongDual ℝ (E × ℝ) := p₀ - (δ_p / (‖(q_star t).2‖ + M_B + 1)) •
      ContinuousLinearMap.snd ℝ E ℝ
    let rad : ℝ := δ_p / (‖(q_star t).2‖ + M_B + 1) / 2
    obtain ⟨p, hp_ball, hp_D⟩ := mem_closure_iff.mp (hD_dense p₁)
      (ball p₁ (min rad (η / (M_B + ‖q_star t‖ + 1)))) isOpen_ball
      (mem_ball_self (lt_min (by positivity) (by positivity)))
    have hp_dist : ‖p - p₁‖ < min rad (η / (M_B + ‖q_star t‖ + 1)) := by
      simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hp_ball
    have hp_β : 0 ≤ -p (0, 1) := by
      have h1 : |p (0, 1) - p₁ (0, 1)| ≤ ‖p - p₁‖ * ‖((0 : E), (1 : ℝ))‖ := by
        simpa [sub_apply, Real.norm_eq_abs] using (p - p₁).le_opNorm (0, 1)
      have hn1 : ‖((0 : E), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [hn1, mul_one] at h1
      have h2 : p₁ (0, 1) = p₀ (0, 1) - δ_p / (‖(q_star t).2‖ + M_B + 1) := by
        simp [p₁]
      have h3 : ‖p - p₁‖ < rad := lt_of_lt_of_le hp_dist (min_le_left _ _)
      dsimp only [rad] at h3
      linarith [(abs_le.mp h1).2, hβ_nn,
        show 0 < δ_p / (‖(q_star t).2‖ + M_B + 1) by positivity]
    have hp_mem_D' : p ∈ D' := ⟨hp_D, hp_β⟩
    have hp_le := ht p hp_mem_D'
    have h_sup_le : sSup ((fun u : U ↦ p (f t (x_star t) u, L t (x_star t) u)) '' univ) ≤
        s₀ + 2 * η := by
      refine csSup_le (univ_nonempty.image _) ?_
      rintro _ ⟨u, _, rfl⟩
      have h0 : p₀ (f t (x_star t) u, L t (x_star t) u) ≤ s₀ :=
        (hsep_Q _ ⟨u, rfl, le_rfl⟩).le
      have h1 : |p (f t (x_star t) u, L t (x_star t) u) -
          p₁ (f t (x_star t) u, L t (x_star t) u)| ≤
          ‖p - p₁‖ * M_B :=
        (show |p (f t (x_star t) u, L t (x_star t) u) -
            p₁ (f t (x_star t) u, L t (x_star t) u)| ≤
            ‖p - p₁‖ * ‖(f t (x_star t) u, L t (x_star t) u)‖ by
          have h := (p - p₁).le_opNorm (f t (x_star t) u, L t (x_star t) u)
          simpa only [sub_apply, Real.norm_eq_abs] using h).trans
          (mul_le_mul_of_nonneg_left (h_u_bd u) (norm_nonneg _))
      have h2 : ‖p - p₁‖ * M_B ≤ η := by
        have := mul_le_mul_of_nonneg_right
          ((lt_of_lt_of_le hp_dist (min_le_right _ _)).le) hMB_nn
        calc ‖p - p₁‖ * M_B
            ≤ η / (M_B + ‖q_star t‖ + 1) * M_B := this
          _ ≤ η / (M_B + ‖q_star t‖ + 1) * (M_B + ‖q_star t‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (q_star t)]) (by positivity)
          _ = η := by field_simp
      have h3 : p₁ (f t (x_star t) u, L t (x_star t) u) -
          p₀ (f t (x_star t) u, L t (x_star t) u) ≤ η := by
        have h_eval : p₁ (f t (x_star t) u, L t (x_star t) u) -
            p₀ (f t (x_star t) u, L t (x_star t) u) =
            (δ_p / (‖(q_star t).2‖ + M_B + 1)) * (-L t (x_star t) u) := by
          simp only [p₁, sub_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
        rw [h_eval]
        have hL_abs : |L t (x_star t) u| ≤ M_B := by
          have := h_u_bd u; rw [Prod.norm_def, max_le_iff] at this
          simpa [Real.norm_eq_abs] using this.2
        have hc_nn : 0 ≤ δ_p / (‖(q_star t).2‖ + M_B + 1) := by positivity
        calc (δ_p / (‖(q_star t).2‖ + M_B + 1)) * (-L t (x_star t) u)
            ≤ (δ_p / (‖(q_star t).2‖ + M_B + 1)) * |L t (x_star t) u| :=
              mul_le_mul_of_nonneg_left (neg_le_abs _) hc_nn
          _ ≤ (δ_p / (‖(q_star t).2‖ + M_B + 1)) * (‖(q_star t).2‖ + M_B + 1) :=
              mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (q_star t).2]) hc_nn
          _ = δ_p := by field_simp
          _ ≤ η := min_le_left _ _
      linarith [(abs_le.mp h1).2]
    have h_q_gt : s₀ + 2 * η < p (q_star t) := by
      have h1 : |p (q_star t) - p₁ (q_star t)| ≤ ‖p - p₁‖ * ‖q_star t‖ := by
        simpa [sub_apply] using (p - p₁).le_opNorm (q_star t)
      have h2 : ‖p - p₁‖ * ‖q_star t‖ < η := by
        have hlt := lt_of_lt_of_le hp_dist (min_le_right _ _)
        have hden : 0 < M_B + ‖q_star t‖ + 1 := by positivity
        calc ‖p - p₁‖ * ‖q_star t‖
            ≤ ‖p - p₁‖ * (M_B + ‖q_star t‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
          _ < η / (M_B + ‖q_star t‖ + 1) * (M_B + ‖q_star t‖ + 1) :=
              mul_lt_mul_of_pos_right hlt hden
          _ = η := by field_simp
      have h3 : p₀ (q_star t) - p₁ (q_star t) ≤ η := by
        have h_eval : p₀ (q_star t) - p₁ (q_star t) =
            (δ_p / (‖(q_star t).2‖ + M_B + 1)) * (q_star t).2 := by
          simp only [p₁, sub_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
        rw [h_eval]
        have hc_nn : 0 ≤ δ_p / (‖(q_star t).2‖ + M_B + 1) := by positivity
        calc (δ_p / (‖(q_star t).2‖ + M_B + 1)) * (q_star t).2
            ≤ (δ_p / (‖(q_star t).2‖ + M_B + 1)) * |(q_star t).2| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hc_nn
          _ ≤ (δ_p / (‖(q_star t).2‖ + M_B + 1)) * (‖(q_star t).2‖ + M_B + 1) :=
              mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; linarith) hc_nn
          _ = δ_p := by field_simp
          _ ≤ η := min_le_left _ _
      have h_η_eq : p₀ (q_star t) - s₀ = 4 * η := by dsimp only [η]; ring
      have h1_lo : -(η) < p (q_star t) - p₁ (q_star t) := by
        linarith [(abs_le.mp h1).1, h2]
      linarith [h_η_eq, h1_lo, h3]
    linarith
  -- Final Filippov selection using measurable representatives `w_m`, `l_m`
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let g_sel : ℝ → U → E := fun t u ↦ f t (x_star t) u
  let L_sel : ℝ → U → ℝ := fun t u ↦ L t (x_star t) u
  have hx_star_cont_all : Continuous x_star := xC.continuous.comp continuous_projIcc
  let w_m : ℝ → E := hw_int.aestronglyMeasurable.mk w_star
  let l_m : ℝ → ℝ := hl_int.aestronglyMeasurable.mk l_star
  have hw_ae_m : w_star =ᵐ[volume.restrict (Icc a b)] w_m :=
    hw_int.aestronglyMeasurable.ae_eq_mk
  have hl_ae_m : l_star =ᵐ[volume.restrict (Icc a b)] l_m :=
    hl_int.aestronglyMeasurable.ae_eq_mk
  have hw_m_meas : Measurable w_m :=
    hw_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hl_m_meas : Measurable l_m :=
    hl_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hQ_m : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∃ u : U, g_sel t u = w_m t ∧ L_sel t u ≤ l_m t := by
    filter_upwards [hQ_mem, hw_ae_m, hl_ae_m] with t ht h1 h2
    obtain ⟨u, hfu, hLu⟩ := ht
    exact ⟨u, hfu.symm.trans h1, hLu.trans_eq h2⟩
  let S_bad : Set ℝ := {t : ℝ | ¬ ∃ u : U, g_sel t u = w_m t ∧ L_sel t u ≤ l_m t}
  obtain ⟨N_bad, hSN_sub, hN_meas, hN_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hQ_m)
  let u₀ := Classical.arbitrary U
  let v_mod : ℝ → E := fun t ↦ if t ∈ N_bad then g_sel t u₀ else w_m t
  let r_mod : ℝ → ℝ := fun t ↦ if t ∈ N_bad then L_sel t u₀ else l_m t
  have hv_mod_meas : Measurable v_mod :=
    Measurable.ite hN_meas
      (hf_cont.comp ((continuous_id.prodMk hx_star_cont_all).prodMk continuous_const)).measurable
      hw_m_meas
  have hr_mod_meas : Measurable r_mod :=
    Measurable.ite hN_meas
      (hL_cont.comp ((continuous_id.prodMk hx_star_cont_all).prodMk continuous_const)).measurable
      hl_m_meas
  have hex_mod : ∀ t : ℝ, ∃ u : U, g_sel t u = v_mod t ∧ L_sel t u ≤ r_mod t := fun t ↦ by
    by_cases ht : t ∈ N_bad
    · exact ⟨u₀, by simp [v_mod, ht], by simp [r_mod, ht]⟩
    · have : ∃ u : U, g_sel t u = w_m t ∧ L_sel t u ≤ l_m t := by
        by_contra h; exact ht (hSN_sub h)
      simpa [v_mod, r_mod, ht] using this
  obtain ⟨u_opt, hu_meas, hu_spec⟩ :=
    filippov_measurable_selection (f := g_sel) (L := L_sel) (v := v_mod) (r := r_mod)
      (fun u ↦ (hf_cont.comp
        ((continuous_id.prodMk hx_star_cont_all).prodMk continuous_const)).measurable)
      (fun t ↦ hf_cont.comp ((continuous_const (y := (t, x_star t))).prodMk continuous_id))
      (fun u ↦ (hL_cont.comp
        ((continuous_id.prodMk hx_star_cont_all).prodMk continuous_const)).measurable)
      (fun t ↦ hL_cont.comp ((continuous_const (y := (t, x_star t))).prodMk continuous_id))
      hv_mod_meas hr_mod_meas hex_mod
  have hN_ae : ∀ᵐ t ∂volume.restrict (Icc a b), t ∉ N_bad := by
    rw [ae_iff]
    exact (by simpa only [Classical.not_not, Set.ofPred_mem_eq] using hN_zero)
  have hadm_opt : IsConstrainedBolzaAdmissible f a b x₀ K_state K_end univ x_star u_opt := by
    refine ⟨hu_meas, fun _ _ ↦ mem_univ _, hx_star_a, hx_star_ac, hx_star_K, hx_star_end, ?_⟩
    filter_upwards [hx_star_der, hw_ae_m, hN_ae] with t hd hwm hnt
    have hfu := (hu_spec t).1
    simp only [v_mod, hnt, ↓reduceIte, g_sel] at hfu
    rwa [hfu, ← hwm]
  refine ⟨x_star, u_opt, hadm_opt, fun x u hadm ↦ ?_⟩
  have hcost_opt : bolzaCost L Φ a b x_star u_opt ≤ Φ (x_star b) + ∫ t in a..b, l_star t := by
    have hL_opt_bd : ∀ᵐ t ∂volume.restrict (Icc a b), ‖L t (x_star t) (u_opt t)‖ ≤ M_B := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs]
      have hxt_bd : ‖x_star t‖ ≤ R := by
        by_contra hgt; push Not at hgt
        obtain ⟨M, hM⟩ := hx_star_unif ((‖x_star t‖ - R) / 2) (by linarith)
        have h1 := hM M le_rfl t ht; have h2 := hxn_bd (φ₁ M) t ht
        have h3 := norm_sub_norm_le (x_star t) (xn (φ₁ M) t)
        rw [norm_sub_rev] at h1; linarith
      exact (hL_growth t ht _ _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hxt_bd) hC)
    have hL_opt_int : IntegrableOn (fun t ↦ L t (x_star t) (u_opt t)) (Icc a b) :=
      integrableOn_comp_cont_meas' hab.le hL_cont hx_star_cont_all.continuousOn hu_meas
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) hL_opt_bd
    have hle_int : ∫ t in a..b, L t (x_star t) (u_opt t) ≤ ∫ t in a..b, l_star t := by
      refine intervalIntegral.integral_mono_ae_restrict hab.le
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hL_opt_int)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hl_int) ?_
      filter_upwards [hl_ae_m, hN_ae] with t hlm hnt
      have hLu := (hu_spec t).2
      simp only [r_mod, hnt, ↓reduceIte, L_sel] at hLu
      linarith
    change Φ (x_star b) + ∫ t in a..b, L t (x_star t) (u_opt t) ≤ _
    linarith
  exact (hcost_opt.trans hcost_star).trans (csInf_le hcosts_bdd ⟨x, u, hadm, rfl⟩)

end ConstrainedExistence

end OptimizationDynamics.OptimalControl
