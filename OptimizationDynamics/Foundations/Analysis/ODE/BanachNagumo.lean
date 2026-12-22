/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Analysis.Calculus.TangentCone
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory
import OptimizationDynamics.Foundations.Analysis.ODE.Nagumo
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OptimizationDynamics.Foundations.Analysis.ODE.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Banach-space Nagumo viability and Zorn ε-approximate viable curves

Provides the unified Zorn-lemma ε-approximate viable-trajectory engine, Martin's Nagumo
viability theorem for locally Lipschitz ODEs on arbitrary closed sets in **arbitrary real
Banach spaces**, and the exact Nagumo tangency characterization for
`ODE.globalLipschitzFlow` on Banach spaces.
-/

public section

open Filter Function MeasureTheory Metric Set
open OptimizationDynamics.VariationalAnalysis
open scoped Topology NNReal

namespace ODE

/-! ### Unified Zorn ε-approximate viable curve construction (arbitrary Banach spaces) -/

/-- Data of an `ε`-approximate viable trajectory on `[0, τ]` for the Zorn construction. -/
structure ViableApprox (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (G : E → Set E) (x₀ : E) (T R M ε : ℝ) where
  /-- Current terminal time in `[0, T]`. -/
  τ : ℝ
  hτ0 : 0 ≤ τ
  hτT : τ ≤ T
  /-- Approximate trajectory curve. -/
  γ : ℝ → E
  /-- Nearby evaluation points witnessing the inclusion membership. -/
  z : ℝ → E
  /-- Integrable velocity selection driving `γ`. -/
  v : ℝ → E
  hγ0 : γ 0 = x₀
  hγτ : γ τ ∈ K
  hLip : LipschitzOnWith M.toNNReal γ (Icc 0 τ)
  hγR : ∀ s ∈ Icc 0 τ, dist (γ s) x₀ ≤ R
  hdistK : ∀ s ∈ Icc 0 τ, Metric.infDist (γ s) K ≤ M * ε
  hzγ : ∀ s ∈ Icc 0 τ, dist (z s) (γ s) ≤ M * ε
  hv_int : IntegrableOn v (Icc 0 τ) volume
  hv_eq : ∀ s ∈ Icc 0 τ, γ s = x₀ + ∫ r in (0 : ℝ)..s, v r
  hv_norm : ∀ s ∈ Ico 0 τ, ‖v s‖ ≤ M
  hv_mem : ∀ s ∈ Ico 0 τ, v s ∈ G (z s)

instance instPreorderViableApprox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {G : E → Set E} {x₀ : E} {T R M ε : ℝ} :
    Preorder (ViableApprox E K G x₀ T R M ε) where
  le a b := a.τ ≤ b.τ ∧ EqOn a.γ b.γ (Icc 0 a.τ) ∧
    EqOn a.z b.z (Ico 0 a.τ) ∧ EqOn a.v b.v (Ico 0 a.τ)
  le_refl a := ⟨le_rfl, eqOn_refl _ _, eqOn_refl _ _, eqOn_refl _ _⟩
  le_trans a b c hab hbc :=
    ⟨hab.1.trans hbc.1,
      fun s hs ↦ (hab.2.1 hs).trans (hbc.2.1 ⟨hs.1, hs.2.trans hab.1⟩),
      fun s hs ↦ (hab.2.2.1 hs).trans (hbc.2.2.1 ⟨hs.1, hs.2.trans_le hab.1⟩),
      fun s hs ↦ (hab.2.2.2 hs).trans (hbc.2.2.2 ⟨hs.1, hs.2.trans_le hab.1⟩)⟩

theorem exists_viable_approx
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsClosed K)
    {G : E → Set E} {x₀ : E} (hx₀ : x₀ ∈ K)
    {T R M ε : ℝ} (hT : 0 < T) (hM : 0 < M) (hε : 0 < ε) (hR : 0 ≤ R)
    (hstep : ∀ x ∈ K, dist x x₀ ≤ R → ∀ δ > 0,
      ∃ h ∈ Ioo 0 (min ε δ), ∃ y ∈ K, h⁻¹ • (y - x) ∈ G x ∧ ‖h⁻¹ • (y - x)‖ ≤ M)
    (hgrow : ∀ (a : ViableApprox E K G x₀ T R M ε), a.τ < T → dist (a.γ a.τ) x₀ + M * ε ≤ R) :
    ∃ γ z v : ℝ → E,
      γ 0 = x₀ ∧ γ T ∈ K ∧ LipschitzOnWith M.toNNReal γ (Icc 0 T) ∧
      (∀ s ∈ Icc 0 T, dist (γ s) x₀ ≤ R) ∧
      (∀ s ∈ Icc 0 T, Metric.infDist (γ s) K ≤ M * ε) ∧
      (∀ s ∈ Icc 0 T, dist (z s) (γ s) ≤ M * ε) ∧
      IntegrableOn v (Icc 0 T) volume ∧
      (∀ s ∈ Icc 0 T, γ s = x₀ + ∫ r in (0 : ℝ)..s, v r) ∧
      (∀ s ∈ Ico 0 T, ‖v s‖ ≤ M) ∧
      (∀ s ∈ Ico 0 T, v s ∈ G (z s)) := by
  classical
  let base : ViableApprox E K G x₀ T R M ε :=
    { τ := 0
      hτ0 := le_rfl
      hτT := hT.le
      γ := fun _ ↦ x₀
      z := fun _ ↦ x₀
      v := fun _ ↦ 0
      hγ0 := rfl
      hγτ := hx₀
      hLip := LipschitzOnWith.of_dist_le_mul fun p _ q _ ↦ by
        simp only [dist_self]
        exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
      hγR := fun _ _ ↦ by simpa only [dist_self] using hR
      hdistK := fun _ _ ↦ by
        rw [Metric.infDist_zero_of_mem hx₀]
        exact mul_nonneg hM.le hε.le
      hzγ := fun _ _ ↦ by simp [mul_nonneg hM.le hε.le]
      hv_int := integrableOn_zero
      hv_eq := fun s hs ↦ by
        have hs0 : s = 0 := le_antisymm hs.2 hs.1
        rw [hs0]; simp
      hv_norm := fun s hs ↦ False.elim (lt_irrefl 0 (hs.1.trans_lt hs.2))
      hv_mem := fun s hs ↦ False.elim (lt_irrefl 0 (hs.1.trans_lt hs.2)) }
  have hchain : ∀ c : Set (ViableApprox E K G x₀ T R M ε),
      IsChain (· ≤ ·) c → ∃ ub, ∀ a ∈ c, a ≤ ub := by
    intro c hc
    by_cases hne : c.Nonempty
    swap
    · exact ⟨base, fun a ha ↦ (hne ⟨a, ha⟩).elim⟩
    let τs : Set ℝ := ViableApprox.τ '' c
    have hτs_ne : τs.Nonempty := hne.image _
    have hτs_bdd : BddAbove τs := ⟨T, by rintro _ ⟨a, _, rfl⟩; exact a.hτT⟩
    set τstar : ℝ := sSup τs
    have hτstar_T : τstar ≤ T := csSup_le hτs_ne fun _ ⟨a, _, ha⟩ ↦ ha ▸ a.hτT
    by_cases hatt : τstar ∈ τs
    · obtain ⟨a, hac, ha_eq⟩ := hatt
      refine ⟨a, fun b hbc ↦ ?_⟩
      rcases hc.total hbc hac with hba | hab
      · exact hba
      · have heq : a.τ = b.τ := le_antisymm hab.1 (ha_eq ▸ le_csSup hτs_bdd ⟨b, hbc, rfl⟩)
        refine ⟨heq.symm.le, ?_, ?_, ?_⟩
        · intro s hs; exact (hab.2.1 (by rwa [heq])).symm
        · intro s hs; exact (hab.2.2.1 (by rwa [heq])).symm
        · intro s hs; exact (hab.2.2.2 (by rwa [heq])).symm
    have hτstar_pos : 0 < τstar := by
      obtain ⟨a, hac⟩ := hne
      have hlt : a.τ < τstar := (le_csSup hτs_bdd ⟨a, hac, rfl⟩).lt_of_ne fun heq ↦
        hatt ⟨a, hac, heq⟩
      exact a.hτ0.trans_lt hlt
    have hex_above (t : ℝ) (ht : t < τstar) : ∃ a ∈ c, t < a.τ := by
      obtain ⟨_, ⟨a, hac, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hτs_ne ht
      exact ⟨a, hac, hgt⟩
    let SubA := {a : ViableApprox E K G x₀ T R M ε // a ∈ c}
    have hlt_tau (a : SubA) : a.1.τ < τstar :=
      (le_csSup hτs_bdd ⟨a.1, a.2, rfl⟩).lt_of_ne fun heq ↦ hatt ⟨a.1, a.2, heq⟩
    let nextSub (n : ℕ) (a : SubA) : SubA :=
      let h := hex_above _ (max_lt (hlt_tau a) (sub_lt_self τstar (by positivity :
        (0 : ℝ) < 1 / ((n : ℝ) + 1))))
      ⟨h.choose, h.choose_spec.1⟩
    let seq : ℕ → SubA := Nat.rec ⟨hne.choose, hne.choose_spec⟩ nextSub
    have hseq_gt (n : ℕ) : max (seq n).1.τ (τstar - 1 / ((n : ℝ) + 1)) < (seq (n + 1)).1.τ := by
      change max (seq n).1.τ (τstar - 1 / ((n : ℝ) + 1)) < (nextSub n (seq n)).1.τ
      exact (hex_above _ (max_lt (hlt_tau (seq n)) (sub_lt_self τstar (by positivity :
        (0 : ℝ) < 1 / ((n : ℝ) + 1))))).choose_spec.2
    have hseq_strict : StrictMono (fun n ↦ (seq n).1.τ) :=
      strictMono_nat_of_lt_succ fun n ↦ (le_max_left _ _).trans_lt (hseq_gt n)
    have hseq_le {n m : ℕ} (hnm : n ≤ m) : (seq n).1 ≤ (seq m).1 := by
      rcases hc.total (seq n).2 (seq m).2 with h | h
      · exact h
      · have hnm' : n = m := hseq_strict.injective (le_antisymm (hseq_strict.monotone hnm) h.1)
        subst hnm'; exact le_rfl
    have hseq_tendsto : Tendsto (fun n ↦ (seq n).1.τ) atTop (𝓝 τstar) := by
      have hlo : Tendsto (fun n : ℕ ↦ τstar - 1 / ((n : ℝ) + 1)) atTop (𝓝 τstar) := by
        simpa only [sub_zero] using
          tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo.comp (tendsto_sub_atTop_nat 1))
        tendsto_const_nhds ?_ (.of_forall fun n ↦ (hlt_tau (seq n)).le)
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      change τstar - 1 / (((k + 1 - 1 : ℕ) : ℝ) + 1) ≤ (seq (k + 1)).1.τ
      simpa only [add_tsub_cancel_right] using (le_max_right _ _).trans (hseq_gt k).le
    have hMnn : (M.toNNReal : ℝ) = M := Real.coe_toNNReal M hM.le
    have hseq_cauchy : CauchySeq (fun n ↦ (seq n).1.γ (seq n).1.τ) := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      obtain ⟨N, hN⟩ := (hseq_tendsto.eventually
        (Ioo_mem_nhds (sub_lt_self τstar (div_pos hδ (by positivity : 0 < 2 * M)))
          (lt_add_of_pos_right τstar (by positivity : 0 < δ / (2 * M))))).exists_forall_of_atTop
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      suffices hh : ∀ {p q : ℕ}, N ≤ p → p ≤ q →
          dist ((seq p).1.γ (seq p).1.τ) ((seq q).1.γ (seq q).1.τ) < δ by
        rcases le_total m n with hmn | hnm
        · exact hh hm hmn
        · rw [dist_comm]; exact hh hn hnm
      intro p q hp hpq
      rw [(hseq_le hpq).2.1 (right_mem_Icc.mpr (seq p).1.hτ0)]
      have hlip := (seq q).1.hLip.dist_le_mul (seq p).1.τ
        ⟨(seq p).1.hτ0, hseq_strict.monotone hpq⟩ (seq q).1.τ (right_mem_Icc.mpr (seq q).1.hτ0)
      rw [hMnn, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hseq_strict.monotone hpq)),
        neg_sub] at hlip
      have hdiff : (seq q).1.τ - (seq p).1.τ < δ / M := by
        have h1 := (hN p hp).1
        have h2 := (hN q (hp.trans hpq)).2
        have heq : δ / (2 * M) + δ / (2 * M) = δ / M := by ring
        linarith
      calc dist ((seq q).1.γ (seq p).1.τ) ((seq q).1.γ (seq q).1.τ)
          ≤ M * ((seq q).1.τ - (seq p).1.τ) := hlip
        _ < M * (δ / M) := mul_lt_mul_of_pos_left hdiff hM
        _ = δ := by field_simp
    obtain ⟨xstar, hxstar_lim⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
    have hxstar_K : xstar ∈ K :=
      hK.mem_of_tendsto hxstar_lim (.of_forall fun n ↦ (seq n).1.hγτ)
    have hxstar_R : dist xstar x₀ ≤ R :=
      le_of_tendsto (hxstar_lim.dist tendsto_const_nhds) (.of_forall fun n ↦
        (seq n).1.hγR (seq n).1.τ (right_mem_Icc.mpr (seq n).1.hτ0))
    have hex_idx {s : ℝ} (hs : s < τstar) : ∃ n, s < (seq n).1.τ :=
      (hseq_tendsto.eventually (lt_mem_nhds hs)).exists
    let γstar : ℝ → E := fun s ↦
      if hs : s < τstar then (seq (hex_idx hs).choose).1.γ s else xstar
    let zstar : ℝ → E := fun s ↦
      if hs : s < τstar then (seq (hex_idx hs).choose).1.z s else xstar
    let vstar : ℝ → E := fun s ↦
      if hs : s < τstar then (seq (hex_idx hs).choose).1.v s else 0
    have hγstar_eq (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 (seq n).1.τ) :
        γstar s = (seq n).1.γ s := by
      have hlt : s < τstar := hs.2.trans_lt (hlt_tau (seq n))
      dsimp only [γstar]; rw [dite_eq_left hlt]
      set k := (hex_idx hlt).choose
      rcases le_total n k with hnk | hkn
      · exact ((hseq_le hnk).2.1 hs).symm
      · exact (hseq_le hkn).2.1 ⟨hs.1, (hex_idx hlt).choose_spec.le⟩
    have hzstar_eq (n : ℕ) {s : ℝ} (hs : s ∈ Ico 0 (seq n).1.τ) :
        zstar s = (seq n).1.z s := by
      have hlt : s < τstar := hs.2.trans (hlt_tau (seq n))
      dsimp only [zstar]; rw [dite_eq_left hlt]
      set k := (hex_idx hlt).choose
      rcases le_total n k with hnk | hkn
      · exact ((hseq_le hnk).2.2.1 hs).symm
      · exact (hseq_le hkn).2.2.1 ⟨hs.1, (hex_idx hlt).choose_spec⟩
    have hvstar_eq (n : ℕ) {s : ℝ} (hs : s ∈ Ico 0 (seq n).1.τ) :
        vstar s = (seq n).1.v s := by
      have hlt : s < τstar := hs.2.trans (hlt_tau (seq n))
      dsimp only [vstar]; rw [dite_eq_left hlt]
      set k := (hex_idx hlt).choose
      rcases le_total n k with hnk | hkn
      · exact ((hseq_le hnk).2.2.2 hs).symm
      · exact (hseq_le hkn).2.2.2 ⟨hs.1, (hex_idx hlt).choose_spec⟩
    have hγstar_lip_lt {p q : ℝ} (hp0 : 0 ≤ p) (hp : p < τstar) (hq0 : 0 ≤ q) (hq : q < τstar) :
        dist (γstar p) (γstar q) ≤ M * dist p q := by
      obtain ⟨n, hn⟩ := hex_idx (max_lt hp hq)
      have hp' : p ∈ Icc 0 (seq n).1.τ := ⟨hp0, (le_max_left p q).trans hn.le⟩
      have hq' : q ∈ Icc 0 (seq n).1.τ := ⟨hq0, (le_max_right p q).trans hn.le⟩
      rw [hγstar_eq n hp', hγstar_eq n hq']
      have hlip := (seq n).1.hLip.dist_le_mul p hp' q hq'
      rwa [hMnn] at hlip
    have hγstar_dist_end {p : ℝ} (hp0 : 0 ≤ p) (hp : p < τstar) :
        dist (γstar p) xstar ≤ M * (τstar - p) := by
      have hlim_l : Tendsto (fun n ↦ dist (γstar p) ((seq n).1.γ (seq n).1.τ))
          atTop (𝓝 (dist (γstar p) xstar)) :=
        tendsto_const_nhds.dist hxstar_lim
      have hlim_r : Tendsto (fun n ↦ M * ((seq n).1.τ - p)) atTop (𝓝 (M * (τstar - p))) :=
        (hseq_tendsto.sub_const p).const_mul M
      obtain ⟨N, hN⟩ := hex_idx hp
      refine le_of_tendsto_of_tendsto hlim_l hlim_r (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hpn : p ≤ (seq n).1.τ := hN.le.trans (hseq_strict.monotone hn)
      dsimp only []
      rw [← hγstar_eq n (right_mem_Icc.mpr (seq n).1.hτ0)]
      have hl := hγstar_lip_lt hp0 hp (seq n).1.hτ0 (hlt_tau (seq n))
      rwa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hpn), neg_sub] at hl
    have hvstar_meas : AEStronglyMeasurable vstar (volume.restrict (Ico 0 τstar)) := by
      have hcov : Ico 0 τstar = ⋃ n : ℕ, Ico 0 (seq n).1.τ := by
        ext s; constructor
        · intro hs; obtain ⟨n, hn⟩ := hex_idx hs.2; exact mem_iUnion.mpr ⟨n, hs.1, hn⟩
        · intro hs; obtain ⟨n, hn⟩ := mem_iUnion.mp hs; exact ⟨hn.1, hn.2.trans (hlt_tau (seq n))⟩
      rw [hcov, aestronglyMeasurable_iUnion_iff]
      intro n
      exact ((seq n).1.hv_int.mono_set Ico_subset_Icc_self).aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ico fun s hs ↦ (hvstar_eq n hs).symm)
    have hvstar_int : IntegrableOn vstar (Icc 0 τstar) volume := by
      refine (IntegrableOn.of_bound measure_Ico_lt_top hvstar_meas M ?_).congr_set_ae
        Ico_ae_eq_Icc.symm
      exact ae_restrict_of_forall_mem measurableSet_Ico fun s hs ↦ by
        obtain ⟨n, hn⟩ := hex_idx hs.2
        rw [hvstar_eq n ⟨hs.1, hn⟩]
        exact (seq n).1.hv_norm s ⟨hs.1, hn⟩
    have hvstar_eq_lt {s : ℝ} (hs0 : 0 ≤ s) (hs : s < τstar) :
        γstar s = x₀ + ∫ r in (0 : ℝ)..s, vstar r := by
      obtain ⟨n, hn⟩ := hex_idx hs
      rw [hγstar_eq n ⟨hs0, hn.le⟩, (seq n).1.hv_eq s ⟨hs0, hn.le⟩]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      have hne_s : ∀ᵐ r : ℝ, r ≠ s := by simp [ae_iff, measure_singleton]
      filter_upwards [hne_s] with r hr hmem
      rw [uIoc_of_le hs0] at hmem
      exact (hvstar_eq n ⟨hmem.1.le, (hmem.2.lt_of_ne hr).trans hn⟩).symm
    let ub : ViableApprox E K G x₀ T R M ε :=
      { τ := τstar
        hτ0 := hτstar_pos.le
        hτT := hτstar_T
        γ := γstar
        z := zstar
        v := vstar
        hγ0 := by
          obtain ⟨n, hn⟩ := hex_idx hτstar_pos
          rw [hγstar_eq n ⟨le_rfl, (seq n).1.hτ0⟩, (seq n).1.hγ0]
        hγτ := by simp [γstar, hxstar_K]
        hLip := by
          apply LipschitzOnWith.of_dist_le_mul
          rw [hMnn]
          intro p hp q hq
          by_cases hpt : p < τstar
          · by_cases hqt : q < τstar
            · exact hγstar_lip_lt hp.1 hpt hq.1 hqt
            · have hqeq : q = τstar := le_antisymm hq.2 (le_of_not_gt hqt); subst hqeq
              rw [show γstar τstar = xstar by simp [γstar],
                Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hp.2), neg_sub]
              exact hγstar_dist_end hp.1 hpt
          · have hpeq : p = τstar := le_antisymm hp.2 (le_of_not_gt hpt); subst hpeq
            by_cases hqt : q < τstar
            · rw [show γstar τstar = xstar by simp [γstar], dist_comm,
                Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq.2)]
              exact hγstar_dist_end hq.1 hqt
            · have hqeq : q = τstar := le_antisymm hq.2 (le_of_not_gt hqt); subst hqeq; simp
        hγR := fun s hs ↦ by
          by_cases hst : s < τstar
          · obtain ⟨n, hn⟩ := hex_idx hst
            rw [hγstar_eq n ⟨hs.1, hn.le⟩]; exact (seq n).1.hγR s ⟨hs.1, hn.le⟩
          · have heq : s = τstar := le_antisymm hs.2 (le_of_not_gt hst); subst heq
            simpa [γstar] using hxstar_R
        hdistK := fun s hs ↦ by
          by_cases hst : s < τstar
          · obtain ⟨n, hn⟩ := hex_idx hst
            rw [hγstar_eq n ⟨hs.1, hn.le⟩]; exact (seq n).1.hdistK s ⟨hs.1, hn.le⟩
          · have heq : s = τstar := le_antisymm hs.2 (le_of_not_gt hst); subst heq
            simp [γstar, Metric.infDist_zero_of_mem hxstar_K, mul_nonneg hM.le hε.le]
        hzγ := fun s hs ↦ by
          by_cases hst : s < τstar
          · obtain ⟨n, hn⟩ := hex_idx hst
            rw [hzstar_eq n ⟨hs.1, hn⟩, hγstar_eq n ⟨hs.1, hn.le⟩]
            exact (seq n).1.hzγ s ⟨hs.1, hn.le⟩
          · have heq : s = τstar := le_antisymm hs.2 (le_of_not_gt hst); subst heq
            simp [γstar, zstar, mul_nonneg hM.le hε.le]
        hv_int := hvstar_int
        hv_eq := fun s hs ↦ by
          by_cases hst : s < τstar
          · exact hvstar_eq_lt hs.1 hst
          · have heq : s = τstar := le_antisymm hs.2 (le_of_not_gt hst); subst heq
            rw [show γstar τstar = xstar by simp [γstar]]
            have hI : IntervalIntegrable vstar volume 0 τstar :=
              (intervalIntegrable_iff_integrableOn_Icc_of_le hτstar_pos.le).mpr hvstar_int
            have hcont : ContinuousOn (fun t ↦ x₀ + ∫ r in (0 : ℝ)..t, vstar r) (Icc 0 τstar) :=
              continuousOn_const.add (by
                simpa only [uIcc_of_le hτstar_pos.le] using
                  intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc)
            have hrhs : Tendsto (fun n ↦ x₀ + ∫ r in (0 : ℝ)..(seq n).1.τ, vstar r)
                atTop (𝓝 (x₀ + ∫ r in (0 : ℝ)..τstar, vstar r)) :=
              (hcont.continuousWithinAt (right_mem_Icc.mpr hτstar_pos.le)).tendsto.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto
                  (.of_forall fun n ↦ ⟨(seq n).1.hτ0, (hlt_tau (seq n)).le⟩))
            exact tendsto_nhds_unique hxstar_lim (hrhs.congr fun n ↦ by
              rw [← hvstar_eq_lt (seq n).1.hτ0 (hlt_tau (seq n)),
                hγstar_eq n (right_mem_Icc.mpr (seq n).1.hτ0)])
        hv_norm := fun s hs ↦ by
          obtain ⟨n, hn⟩ := hex_idx hs.2
          rw [hvstar_eq n ⟨hs.1, hn⟩]; exact (seq n).1.hv_norm s ⟨hs.1, hn⟩
        hv_mem := fun s hs ↦ by
          obtain ⟨n, hn⟩ := hex_idx hs.2
          rw [hvstar_eq n ⟨hs.1, hn⟩, hzstar_eq n ⟨hs.1, hn⟩]
          exact (seq n).1.hv_mem s ⟨hs.1, hn⟩ }
    refine ⟨ub, fun a hac ↦ ?_⟩
    have ha_lt : a.τ < τstar := (le_csSup hτs_bdd ⟨a, hac, rfl⟩).lt_of_ne fun heq ↦
      hatt ⟨a, hac, heq⟩
    obtain ⟨n, hn⟩ := hex_idx ha_lt
    have ha_le : a ≤ (seq n).1 := by
      rcases hc.total hac (seq n).2 with h | h
      · exact h
      · exact False.elim (lt_irrefl _ (hn.trans_le h.1))
    exact ha_le.trans ⟨(hlt_tau (seq n)).le, fun s hs ↦ (hγstar_eq n hs).symm,
      fun s hs ↦ (hzstar_eq n hs).symm, fun s hs ↦ (hvstar_eq n hs).symm⟩
  obtain ⟨m, hm⟩ := zorn_le hchain
  have hm_eq : m.τ = T := by
    by_contra hne
    have hlt : m.τ < T := m.hτT.lt_of_ne hne
    have hR_room : dist (m.γ m.τ) x₀ + M * ε ≤ R := hgrow m hlt
    have hR_le : dist (m.γ m.τ) x₀ ≤ R := m.hγR m.τ (right_mem_Icc.mpr m.hτ0)
    obtain ⟨h, ⟨hh_pos, hh_lt⟩, y, hyK, hvG, hv_norm⟩ :=
      hstep (m.γ m.τ) m.hγτ hR_le (T - m.τ) (sub_pos.mpr hlt)
    have hh_ε : h < ε := hh_lt.trans_le (min_le_left _ _)
    have hh_T : m.τ + h ≤ T := by linarith [hh_lt.trans_le (min_le_right _ _)]
    set v₀ : E := h⁻¹ • (y - m.γ m.τ)
    have hMnn : (M.toNNReal : ℝ) = M := Real.coe_toNNReal M hM.le
    let ext : ViableApprox E K G x₀ T R M ε :=
      { τ := m.τ + h
        hτ0 := by linarith [m.hτ0]
        hτT := hh_T
        γ := fun s ↦ if s ≤ m.τ then m.γ s else m.γ m.τ + (s - m.τ) • v₀
        z := fun s ↦ if s < m.τ then m.z s else m.γ m.τ
        v := fun s ↦ if s < m.τ then m.v s else v₀
        hγ0 := by simp [m.hτ0, m.hγ0]
        hγτ := by
          rw [ite_eq_right (not_le_of_gt (by linarith)), add_sub_cancel_left]
          change m.γ m.τ + h • (h⁻¹ • (y - m.γ m.τ)) ∈ K
          rw [smul_smul, mul_inv_cancel₀ hh_pos.ne', one_smul, add_sub_cancel]; exact hyK
        hLip := by
          apply LipschitzOnWith.of_dist_le_mul; rw [hMnn]
          intro s hs t ht
          suffices hh : ∀ {p q : ℝ}, p ∈ Icc 0 (m.τ + h) → q ∈ Icc 0 (m.τ + h) → p ≤ q →
              dist (if p ≤ m.τ then m.γ p else m.γ m.τ + (p - m.τ) • v₀)
                (if q ≤ m.τ then m.γ q else m.γ m.τ + (q - m.τ) • v₀) ≤ M * dist p q by
            rcases le_total s t with hst | hts
            · exact hh hs ht hst
            · simpa only [dist_comm] using hh ht hs hts
          intro p q hp hq hpq
          by_cases hqm : q ≤ m.τ
          · rw [ite_eq_left (hpq.trans hqm), ite_eq_left hqm]
            have hlip := m.hLip.dist_le_mul p ⟨hp.1, hpq.trans hqm⟩ q ⟨hq.1, hqm⟩
            rwa [hMnn] at hlip
          · by_cases hmp : m.τ ≤ p
            · have hp_val : (if p ≤ m.τ then m.γ p else m.γ m.τ + (p - m.τ) • v₀) =
                  m.γ m.τ + (p - m.τ) • v₀ := by
                split_ifs with hpm
                · have : p = m.τ := le_antisymm hpm hmp; subst this; simp
                · rfl
              rw [hp_val, ite_eq_right hqm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul,
                show (p - m.τ) - (q - m.τ) = p - q by ring, norm_smul, Real.norm_eq_abs,
                Real.dist_eq, mul_comm]
              exact mul_le_mul_of_nonneg_right hv_norm (abs_nonneg _)
            · have hpm : p ≤ m.τ := le_of_not_ge hmp
              have hmq : m.τ ≤ q := le_of_not_ge hqm
              rw [ite_eq_left hpm, ite_eq_right hqm]
              have hd1 : dist (m.γ p) (m.γ m.τ) ≤ M * (m.τ - p) := by
                have := m.hLip.dist_le_mul p ⟨hp.1, hpm⟩ m.τ (right_mem_Icc.mpr m.hτ0)
                rw [hMnn, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hpm), neg_sub] at this
                exact this
              have hd2 : dist (m.γ m.τ) (m.γ m.τ + (q - m.τ) • v₀) ≤ M * (q - m.τ) := by
                rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
                  Real.norm_of_nonneg (sub_nonneg.mpr hmq), mul_comm]
                exact mul_le_mul_of_nonneg_right hv_norm (sub_nonneg.mpr hmq)
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hpq), neg_sub]
              linarith [dist_triangle (m.γ p) (m.γ m.τ) (m.γ m.τ + (q - m.τ) • v₀)]
        hγR := fun s hs ↦ by
          by_cases hsm : s ≤ m.τ
          · rw [ite_eq_left hsm]; exact m.hγR s ⟨hs.1, hsm⟩
          · rw [ite_eq_right hsm]
            have h1 : dist (m.γ m.τ + (s - m.τ) • v₀) (m.γ m.τ) ≤ M * ε := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith)]
              nlinarith [hs.2, hh_ε, hv_norm]
            linarith [dist_triangle (m.γ m.τ + (s - m.τ) • v₀) (m.γ m.τ) x₀]
        hdistK := fun s hs ↦ by
          by_cases hsm : s ≤ m.τ
          · rw [ite_eq_left hsm]; exact m.hdistK s ⟨hs.1, hsm⟩
          · rw [ite_eq_right hsm]
            have h1 : Metric.infDist (m.γ m.τ + (s - m.τ) • v₀) K ≤ ‖(s - m.τ) • v₀‖ := by
              calc Metric.infDist (m.γ m.τ + (s - m.τ) • v₀) K
                  ≤ dist (m.γ m.τ + (s - m.τ) • v₀) (m.γ m.τ) := Metric.infDist_le_dist_of_mem m.hγτ
                _ = ‖(s - m.τ) • v₀‖ := by rw [dist_eq_norm, add_sub_cancel_left]
            rw [norm_smul, Real.norm_of_nonneg (by linarith)] at h1
            nlinarith [hs.2, hh_ε, hv_norm]
        hzγ := fun s hs ↦ by
          by_cases hsm : s < m.τ
          · rw [ite_eq_left hsm, ite_eq_left hsm.le]; exact m.hzγ s ⟨hs.1, hsm.le⟩
          · rw [ite_eq_right hsm]
            have hsm' : m.τ ≤ s := le_of_not_gt hsm
            by_cases heq : s = m.τ
            · subst heq; simp [mul_nonneg hM.le hε.le]
            · rw [ite_eq_right (not_le_of_gt (hsm'.lt_of_ne' heq)), dist_eq_norm,
                sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hsm')]
              nlinarith [hs.2, hh_ε, hv_norm]
        hv_int := by
          have hunion : Icc 0 (m.τ + h) = Icc 0 m.τ ∪ Icc m.τ (m.τ + h) :=
            (Icc_union_Icc_eq_Icc m.hτ0 (by linarith)).symm
          rw [hunion]
          refine IntegrableOn.union ?_ ?_
          · exact ((m.hv_int.mono_set Ico_subset_Icc_self).congr_fun
              (fun s hs ↦ (ite_eq_left hs.2).symm) measurableSet_Ico).congr_set_ae
              Ico_ae_eq_Icc.symm
          · exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).congr_fun
              (fun s hs ↦ (ite_eq_right (not_lt_of_ge hs.1)).symm) measurableSet_Icc
        hv_eq := fun s hs ↦ by
          by_cases hsm : s ≤ m.τ
          · rw [ite_eq_left hsm, m.hv_eq s ⟨hs.1, hsm⟩]; congr 1
            refine intervalIntegral.integral_congr_ae ?_
            have hne_m : ∀ᵐ r : ℝ, r ≠ m.τ := by simp [ae_iff, measure_singleton]
            filter_upwards [hne_m] with r hr hmem
            rw [uIoc_of_le hs.1] at hmem
            exact (ite_eq_left ((hmem.2.trans hsm).lt_of_ne hr)).symm
          · rw [ite_eq_right hsm]
            have hms : m.τ ≤ s := le_of_not_ge hsm
            have hi1 : IntervalIntegrable (fun r ↦ if r < m.τ then m.v r else v₀) volume 0 m.τ := by
              rw [intervalIntegrable_iff_integrableOn_Ioc_of_le m.hτ0]
              exact ((m.hv_int.mono_set Ico_subset_Icc_self).congr_fun
                (fun r hr ↦ (ite_eq_left hr.2).symm) measurableSet_Ico).congr_set_ae
                  (Ioc_ae_eq_Icc.trans Ico_ae_eq_Icc.symm)
            have hi2 : IntervalIntegrable (fun r ↦ if r < m.τ then m.v r else v₀) volume m.τ s := by
              rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hms]
              exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun
                (fun r hr ↦ (ite_eq_right (not_lt_of_ge hr.1.le)).symm) measurableSet_Ioc
            rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
            have h1 : ∫ r in (0 : ℝ)..m.τ, (if r < m.τ then m.v r else v₀) =
                ∫ r in (0 : ℝ)..m.τ, m.v r := by
              refine intervalIntegral.integral_congr_ae ?_
              have hne_m : ∀ᵐ r : ℝ, r ≠ m.τ := by simp [ae_iff, measure_singleton]
              filter_upwards [hne_m] with r hr hmem
              rw [uIoc_of_le m.hτ0] at hmem
              exact ite_eq_left (hmem.2.lt_of_ne hr)
            have h2 : ∫ r in m.τ..s, (if r < m.τ then m.v r else v₀) = (s - m.τ) • v₀ := by
              have hcongr : ∫ r in m.τ..s, (if r < m.τ then m.v r else v₀) =
                  ∫ _ in m.τ..s, v₀ := by
                refine intervalIntegral.integral_congr_ae ?_
                filter_upwards with r hmem
                rw [uIoc_of_le hms] at hmem
                exact ite_eq_right (not_lt_of_ge hmem.1.le)
              rw [hcongr, intervalIntegral.integral_const]
            rw [h1, h2, ← add_assoc, ← m.hv_eq m.τ (right_mem_Icc.mpr m.hτ0)]
        hv_norm := fun s hs ↦ by
          by_cases hsm : s < m.τ
          · rw [ite_eq_left hsm]; exact m.hv_norm s ⟨hs.1, hsm⟩
          · rw [ite_eq_right hsm]; exact hv_norm
        hv_mem := fun s hs ↦ by
          by_cases hsm : s < m.τ
          · rw [ite_eq_left hsm, ite_eq_left hsm]; exact m.hv_mem s ⟨hs.1, hsm⟩
          · rw [ite_eq_right hsm, ite_eq_right hsm]; exact hvG }
    have hrev := hm (⟨by linarith, fun s hs ↦ (ite_eq_left hs.2).symm,
      fun s hs ↦ (ite_eq_left hs.2).symm, fun s hs ↦ (ite_eq_left hs.2).symm⟩ : m ≤ ext)
    linarith [hrev.1]
  rcases m with ⟨mτ, mhτ0, mhτT, mγ, mz, mv, mhγ0, mhγτ, mhLip, mhγR, mhdistK, mhzγ,
    mhv_int, mhv_eq, mhv_norm, mhv_mem⟩
  dsimp only at hm_eq
  subst hm_eq
  exact ⟨mγ, mz, mv, mhγ0, mhγτ, mhLip, mhγR, mhdistK, mhzγ, mhv_int, mhv_eq, mhv_norm, mhv_mem⟩

/-! ### Martin's Nagumo viability theorem on arbitrary real Banach spaces -/

private lemma gronwall_approx_diff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {L : NNReal} {T r M ε₁ ε₂ : ℝ} {x₀ : E}
    (hLip : LipschitzOnWith L f (closedBall x₀ r))
    {γ₁ z₁ v₁ γ₂ z₂ v₂ : ℝ → E}
    (_hγ₁0 : γ₁ 0 = x₀) (_hγ₂0 : γ₂ 0 = x₀)
    (_hγ₁B : ∀ s ∈ Icc 0 T, dist (γ₁ s) x₀ ≤ r)
    (_hγ₂B : ∀ s ∈ Icc 0 T, dist (γ₂ s) x₀ ≤ r)
    (hz₁B : ∀ s ∈ Icc 0 T, dist (z₁ s) x₀ ≤ r)
    (hz₂B : ∀ s ∈ Icc 0 T, dist (z₂ s) x₀ ≤ r)
    (hz₁ : ∀ s ∈ Icc 0 T, dist (z₁ s) (γ₁ s) ≤ M * ε₁)
    (hz₂ : ∀ s ∈ Icc 0 T, dist (z₂ s) (γ₂ s) ≤ M * ε₂)
    (hv₁_int : IntegrableOn v₁ (Icc 0 T) volume)
    (hv₂_int : IntegrableOn v₂ (Icc 0 T) volume)
    (heq₁ : ∀ s ∈ Icc 0 T, γ₁ s = x₀ + ∫ u in (0 : ℝ)..s, v₁ u)
    (heq₂ : ∀ s ∈ Icc 0 T, γ₂ s = x₀ + ∫ u in (0 : ℝ)..s, v₂ u)
    (herr₁ : ∀ s ∈ Ico 0 T, ‖v₁ s - f (z₁ s)‖ ≤ ε₁)
    (herr₂ : ∀ s ∈ Ico 0 T, ‖v₂ s - f (z₂ s)‖ ≤ ε₂)
    (hT : 0 ≤ T) (hM_nn : 0 ≤ M) (hε₁_nn : 0 ≤ ε₁) (hε₂_nn : 0 ≤ ε₂)
    (hL_nn : 0 ≤ (L : ℝ)) :
    ∀ t ∈ Icc 0 T, ‖γ₁ t - γ₂ t‖ ≤
      ((L : ℝ) * M + 1) * (ε₁ + ε₂) * T * Real.exp ((L : ℝ) * T) := by
  have hcont₁ : ContinuousOn γ₁ (Icc 0 T) := by
    have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hv₁_int
    exact (continuousOn_const.add (by
      simpa only [uIcc_of_le hT] using
        intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc)).congr
      fun s hs ↦ heq₁ s hs
  have hcont₂ : ContinuousOn γ₂ (Icc 0 T) := by
    have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hv₂_int
    exact (continuousOn_const.add (by
      simpa only [uIcc_of_le hT] using
        intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc)).congr
      fun s hs ↦ heq₂ s hs
  set C : ℝ := ((L : ℝ) * M + 1) * (ε₁ + ε₂)
  have hI_diff : ∀ t ∈ Icc 0 T,
      ‖γ₁ t - γ₂ t‖ ≤ C * T + ∫ u in (0 : ℝ)..t, (L : ℝ) * ‖γ₁ u - γ₂ u‖ := by
    intro t ht
    have hi1 : IntervalIntegrable v₁ volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hv₁_int.mono_set (Icc_subset_Icc_right ht.2))
    have hi2 : IntervalIntegrable v₂ volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hv₂_int.mono_set (Icc_subset_Icc_right ht.2))
    have hsub : γ₁ t - γ₂ t = ∫ u in (0 : ℝ)..t, (v₁ u - v₂ u) := by
      rw [heq₁ t ht, heq₂ t ht, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hi1 hi2]
    rw [hsub]
    have hnorm_le : ‖∫ u in (0 : ℝ)..t, (v₁ u - v₂ u)‖ ≤
        ∫ u in (0 : ℝ)..t, (C + (L : ℝ) * ‖γ₁ u - γ₂ u‖) := by
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
      have hi_l : IntervalIntegrable (fun u ↦ ‖v₁ u - v₂ u‖) volume 0 t := (hi1.sub hi2).norm
      have hi_r : IntervalIntegrable (fun u ↦ C + (L : ℝ) * ‖γ₁ u - γ₂ u‖) volume 0 t :=
        intervalIntegrable_const.add
          (((hcont₁.sub hcont₂).norm.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
            ht.1 |>.const_mul (L : ℝ))
      refine intervalIntegral.integral_mono_ae_restrict ht.1 hi_l hi_r ?_
      have hne : ∀ᵐ u : ℝ, u ≠ t := by simp [ae_iff, measure_singleton]
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with u hu hut
      have huI : u ∈ Ico 0 T := ⟨hu.1, (hu.2.lt_of_ne hut).trans_le ht.2⟩
      have huC : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
      have h1 : ‖v₁ u - f (z₁ u)‖ ≤ ε₁ := herr₁ u huI
      have h2 : ‖f (z₂ u) - v₂ u‖ ≤ ε₂ := by rw [norm_sub_rev]; exact herr₂ u huI
      have h3 : ‖f (z₁ u) - f (z₂ u)‖ ≤ (L : ℝ) * ‖z₁ u - z₂ u‖ := by
        simpa only [dist_eq_norm] using hLip.dist_le_mul (z₁ u) (hz₁B u huC) (z₂ u) (hz₂B u huC)
      have h4 : ‖z₁ u - z₂ u‖ ≤ ‖γ₁ u - γ₂ u‖ + M * ε₁ + M * ε₂ := by
        have ht1 := dist_triangle (z₁ u) (γ₁ u) (z₂ u)
        have ht2 := dist_triangle (γ₁ u) (γ₂ u) (z₂ u)
        rw [dist_comm (γ₂ u) (z₂ u)] at ht2
        have hzu1 : dist (z₁ u) (γ₁ u) ≤ M * ε₁ := hz₁ u huC
        have hzu2 : dist (z₂ u) (γ₂ u) ≤ M * ε₂ := hz₂ u huC
        simp only [dist_eq_norm] at ht1 ht2 hzu1 hzu2
        linarith
      have hsplit : v₁ u - v₂ u = (v₁ u - f (z₁ u)) + (f (z₁ u) - f (z₂ u)) + (f (z₂ u) - v₂ u) :=
        by abel
      calc ‖v₁ u - v₂ u‖
          ≤ ‖v₁ u - f (z₁ u)‖ + ‖f (z₁ u) - f (z₂ u)‖ + ‖f (z₂ u) - v₂ u‖ := by
            rw [hsplit]
            exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ ε₁ + (L : ℝ) * (‖γ₁ u - γ₂ u‖ + M * ε₁ + M * ε₂) + ε₂ := by
            nlinarith [hL_nn]
        _ = C + (L : ℝ) * ‖γ₁ u - γ₂ u‖ := by dsimp only [C]; ring
    have hsplit_int : ∫ u in (0 : ℝ)..t, (C + (L : ℝ) * ‖γ₁ u - γ₂ u‖) =
        C * t + ∫ u in (0 : ℝ)..t, (L : ℝ) * ‖γ₁ u - γ₂ u‖ := by
      have hterm_int : IntervalIntegrable (fun u ↦ (L : ℝ) * ‖γ₁ u - γ₂ u‖) volume 0 t :=
        ((hcont₁.sub hcont₂).norm.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
          ht.1 |>.const_mul (L : ℝ)
      rw [intervalIntegral.integral_add intervalIntegrable_const hterm_int,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t C]
    have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
    have hCt : C * t ≤ C * T := mul_le_mul_of_nonneg_left ht.2 hC_nn
    linarith
  have hg_cont : ContinuousOn (fun t ↦ ‖γ₁ t - γ₂ t‖) (Icc 0 T) := (hcont₁.sub hcont₂).norm
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hh := le_mul_exp_integral_of_le_add_integral_mul_l1
    (u := fun t ↦ ‖γ₁ t - γ₂ t‖) (k := fun _ ↦ (L : ℝ))
    hg_cont (integrableOn_const (hs := measure_Icc_lt_top.ne)) (ae_of_all _ fun _ ↦ hL_nn) hI_diff
  intro t ht
  have ht_le := hh t ht
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t (L : ℝ)] at ht_le
  refine ht_le.trans ?_
  calc C * T * Real.exp ((L : ℝ) * t)
      ≤ C * T * Real.exp ((L : ℝ) * T) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL_nn))
          (mul_nonneg hC_nn hT)

/-- **Martin's Nagumo viability theorem on arbitrary real Banach spaces.**
Let `E` be ANY real Banach space (no properness, no finite dimension, no convexity),
`K : Set E` be closed, and `f : E → E` be `L`-Lipschitz on a closed ball `closedBall x₀ r`
around `x₀ ∈ K` with `f x ∈ posTangentConeAt K x` for all `x ∈ K ∩ closedBall x₀ r`.
Then there exists `T > 0` and a `C¹` viable trajectory `γ : ℝ → E` on `[0, T]` with
`γ 0 = x₀`, `γ t ∈ K`, and `HasDerivWithinAt γ (f (γ t)) (Icc 0 T) t` for all `t ∈ [0, T]`.
Adapted from [martin1973] (differs from the continuous-field formulation by assuming a
local Lipschitz bound and constructing approximate curves via Zorn's lemma). -/
@[main_result, cite martin1973 "Differential equations on closed subsets of a Banach space"
  (relation := adapted)]
theorem exists_local_viable_ode_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsClosed K)
    {f : E → E} {x₀ : E} (hx₀ : x₀ ∈ K)
    {L : NNReal} {r : ℝ} (hr : 0 < r)
    (hLip : LipschitzOnWith L f (closedBall x₀ r))
    (htan : ∀ x ∈ K ∩ closedBall x₀ r, f x ∈ posTangentConeAt K x) :
    ∃ T > 0, ∃ γ : ℝ → E,
      γ 0 = x₀ ∧ (∀ t ∈ Icc 0 T, γ t ∈ K) ∧
      (∀ t ∈ Icc 0 T, γ t = x₀ + ∫ s in (0 : ℝ)..t, f (γ s)) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (f (γ t)) (Icc 0 T) t := by
  set M : ℝ := ‖f x₀‖ + (L : ℝ) * r + 2
  have hM_pos : 0 < M := by positivity
  set T : ℝ := r / (2 * M)
  have hT_pos : 0 < T := div_pos hr (by positivity)
  have hMT : M * T = r / 2 := by dsimp only [T]; field_simp
  have hbound_ball (x : E) (hx : x ∈ closedBall x₀ r) : ‖f x‖ ≤ M - 1 := by
    have h1 := hLip.dist_le_mul x hx x₀ (mem_closedBall_self hr.le)
    rw [dist_eq_norm, dist_eq_norm] at h1
    have h2 : ‖x - x₀‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hx
    have h3 : ‖f x‖ ≤ ‖f x₀‖ + ‖f x - f x₀‖ := by
      simpa only [add_sub_cancel] using norm_add_le (f x₀) (f x - f x₀)
    dsimp only [M]; nlinarith [L.coe_nonneg]
  let ε : ℕ → ℝ := fun n ↦ min (1 / 2) (r / (2 * M)) / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := div_pos (lt_min (by norm_num) hT_pos) (by positivity)
  have hε_zero : Tendsto ε atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (min (1 / 2) (r / (2 * M)))
    rw [mul_zero] at h1
    refine h1.congr fun n ↦ ?_
    dsimp only [ε]; ring
  have hMε_le (n : ℕ) : M * ε n ≤ r / 2 := by
    have h1 : ε n ≤ r / (2 * M) :=
      (div_le_self (lt_min (by norm_num) hT_pos).le (by linarith)).trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hM_pos.le
    have h3 : M * (r / (2 * M)) = r / 2 := by field_simp
    linarith
  have happrox (n : ℕ) : ∃ γ z v : ℝ → E,
      γ 0 = x₀ ∧ LipschitzOnWith M.toNNReal γ (Icc 0 T) ∧
      (∀ s ∈ Icc 0 T, dist (γ s) x₀ ≤ r / 2) ∧
      (∀ s ∈ Icc 0 T, dist (z s) x₀ ≤ r) ∧
      (∀ s ∈ Icc 0 T, Metric.infDist (γ s) K ≤ M * ε n) ∧
      (∀ s ∈ Icc 0 T, dist (z s) (γ s) ≤ M * ε n) ∧
      IntegrableOn v (Icc 0 T) volume ∧
      (∀ s ∈ Icc 0 T, γ s = x₀ + ∫ u in (0 : ℝ)..s, v u) ∧
      (∀ s ∈ Ico 0 T, ‖v s - f (z s)‖ ≤ ε n) := by
    have hε_le1 : ε n ≤ 1 / 2 :=
      (div_le_self (lt_min (by norm_num) hT_pos).le (by linarith)).trans (min_le_left _ _)
    obtain ⟨γ, z, v, hγ0, _, hγLip, _, hdistK, hzγ, hv_int, hv_eq, _, hv_mem⟩ :=
      exists_viable_approx hK (G := fun x ↦ ball (f x) (ε n)) hx₀ hT_pos hM_pos (hε_pos n) hr.le
        (fun x hx hxb δ hδ ↦ by
          obtain ⟨h, w, hh_pos, hh0, hw, hqK⟩ :=
            mem_posTangentConeAt_iff_exists_seq_pos.mp (htan x ⟨hx, mem_closedBall.mpr hxb⟩)
          obtain ⟨k, hk1, hk2⟩ :=
            ((hh0.eventually (gt_mem_nhds (lt_min (hε_pos n) hδ))).and
              (hw.eventually (ball_mem_nhds (f x) (hε_pos n)))).exists
          refine ⟨h k, ⟨hh_pos k, hk1⟩, x + h k • w k, hqK k, ?_, ?_⟩
          · have heq : (h k)⁻¹ • (x + h k • w k - x) = w k := by
              rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hh_pos k).ne', one_smul]
            rwa [heq]
          · have heq : (h k)⁻¹ • (x + h k • w k - x) = w k := by
              rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hh_pos k).ne', one_smul]
            rw [heq]
            have hd : ‖w k - f x‖ < ε n := by simpa only [mem_ball, dist_eq_norm] using hk2
            have hfx := hbound_ball x (mem_closedBall.mpr hxb)
            have htri : ‖w k‖ ≤ ‖f x‖ + ‖w k - f x‖ := by
              simpa only [add_sub_cancel] using norm_add_le (f x) (w k - f x)
            linarith)
        (fun a ha ↦ by
          have h1 : dist (a.γ a.τ) x₀ ≤ M * a.τ := by
            have hl := a.hLip.dist_le_mul a.τ (right_mem_Icc.mpr a.hτ0) 0 (left_mem_Icc.mpr a.hτ0)
            rw [a.hγ0, Real.coe_toNNReal M hM_pos.le, Real.dist_eq, sub_zero,
              abs_of_nonneg a.hτ0] at hl
            exact hl
          nlinarith [ha, hMT, hMε_le n])
    have hMnn : (M.toNNReal : ℝ) = M := Real.coe_toNNReal M hM_pos.le
    have hγhalf (s : ℝ) (hs : s ∈ Icc 0 T) : dist (γ s) x₀ ≤ r / 2 := by
      have hl := hγLip.dist_le_mul s hs 0 (left_mem_Icc.mpr hT_pos.le)
      rw [hγ0, hMnn, Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at hl
      nlinarith [hs.2, hMT]
    have hzball (s : ℝ) (hs : s ∈ Icc 0 T) : dist (z s) x₀ ≤ r := by
      linarith [dist_triangle (z s) (γ s) x₀, hzγ s hs, hγhalf s hs, hMε_le n]
    exact ⟨γ, z, v, hγ0, hγLip, hγhalf, hzball, hdistK, hzγ, hv_int, hv_eq,
      fun s hs ↦ (mem_ball_iff_norm.mp (hv_mem s hs)).le⟩
  choose γ z v hγ0 hγLip hγhalf hzball hdistK hzγ hv_int hv_eq herr using happrox
  -- Uniformly Cauchy sequence on `Icc 0 T` by Grönwall comparison.
  set K_G : ℝ := ((L : ℝ) * M + 1) * T * Real.exp ((L : ℝ) * T)
  have hdiff (n m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      dist (γ n t) (γ m t) ≤ K_G * (ε n + ε m) := by
    rw [dist_eq_norm]
    have hh := gronwall_approx_diff hLip (hγ0 n) (hγ0 m)
      (fun s hs ↦ (hγhalf n s hs).trans (half_le_self hr.le))
      (fun s hs ↦ (hγhalf m s hs).trans (half_le_self hr.le))
      (hzball n) (hzball m) (hzγ n) (hzγ m)
      (hv_int n) (hv_int m) (hv_eq n) (hv_eq m) (herr n) (herr m)
      hT_pos.le hM_pos.le (hε_pos n).le (hε_pos m).le L.coe_nonneg t ht
    refine hh.trans_eq ?_; dsimp only [K_G]; ring
  have hpt_cauchy (t : ℝ) (ht : t ∈ Icc 0 T) : CauchySeq (fun n ↦ γ n t) := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hlim : Tendsto (fun n ↦ K_G * (2 * ε n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hε_zero.const_mul 2).const_mul K_G
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 : ε m ≤ ε N := by
      dsimp only [ε]; gcongr
    have h2 : ε n ≤ ε N := by
      dsimp only [ε]; gcongr
    have hK_nn : 0 ≤ K_G := by dsimp only [K_G]; positivity
    exact (hdiff m n t ht).trans_lt (by nlinarith [hN N le_rfl])
  let η : ℝ → E := fun t ↦ if ht : t ∈ Icc 0 T then
    (cauchySeq_tendsto_of_complete (hpt_cauchy t ht)).choose else x₀
  have hη_lim (t : ℝ) (ht : t ∈ Icc 0 T) : Tendsto (fun n ↦ γ n t) atTop (𝓝 (η t)) := by
    dsimp only [η]; rw [dite_eq_left ht]
    exact (cauchySeq_tendsto_of_complete (hpt_cauchy t ht)).choose_spec
  have hη_unif (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : dist (γ n t) (η t) ≤ K_G * ε n := by
    have hlim_l : Tendsto (fun m ↦ dist (γ n t) (γ m t)) atTop (𝓝 (dist (γ n t) (η t))) :=
      tendsto_const_nhds.dist (hη_lim t ht)
    have hlim_r : Tendsto (fun m ↦ K_G * (ε n + ε m)) atTop (𝓝 (K_G * ε n)) := by
      simpa only [add_zero] using (hε_zero.const_add (ε n)).const_mul K_G
    exact le_of_tendsto_of_tendsto hlim_l hlim_r (.of_forall fun m ↦ hdiff n m t ht)
  have hη0 : η 0 = x₀ := tendsto_nhds_unique (hη_lim 0 (left_mem_Icc.mpr hT_pos.le))
    (tendsto_const_nhds.congr fun n ↦ (hγ0 n).symm)
  have hη_mem (t : ℝ) (ht : t ∈ Icc 0 T) : η t ∈ K := by
    have hKne : K.Nonempty := ⟨x₀, hx₀⟩
    refine (hK.mem_iff_infDist_zero hKne).mpr (le_antisymm ?_ Metric.infDist_nonneg)
    have hlim_d : Tendsto (fun n ↦ Metric.infDist (γ n t) K) atTop (𝓝 (Metric.infDist (η t) K)) :=
      (Metric.continuous_infDist_pt K).tendsto (η t) |>.comp (hη_lim t ht)
    have hlim_r : Tendsto (fun n ↦ M * ε n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hε_zero.const_mul M
    exact le_of_tendsto_of_tendsto' hlim_d hlim_r fun n ↦ hdistK n t ht
  have hη_ball (t : ℝ) (ht : t ∈ Icc 0 T) : η t ∈ closedBall x₀ r := by
    rw [mem_closedBall]
    exact le_of_tendsto ((hη_lim t ht).dist tendsto_const_nhds)
      (.of_forall fun n ↦ (hγhalf n t ht).trans (half_le_self hr.le))
  have hη_cont : ContinuousOn η (Icc 0 T) := by
    have hLip_η : LipschitzOnWith M.toNNReal η (Icc 0 T) :=
      LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦
        le_of_tendsto ((hη_lim s hs).dist (hη_lim t ht))
          (.of_forall fun n ↦ (hγLip n).dist_le_mul s hs t ht)
    exact hLip_η.continuousOn
  have hfη_cont : ContinuousOn (fun s ↦ f (η s)) (Icc 0 T) :=
    hLip.continuousOn.comp hη_cont hη_ball
  have hη_int (t : ℝ) (ht : t ∈ Icc 0 T) : η t = x₀ + ∫ s in (0 : ℝ)..t, f (η s) := by
    have hlim_r : Tendsto (fun n ↦ x₀ + ∫ s in (0 : ℝ)..t, v n s)
        atTop (𝓝 (x₀ + ∫ s in (0 : ℝ)..t, f (η s))) := by
      refine tendsto_const_nhds.add ?_
      rw [Metric.tendsto_nhds]
      intro δ hδ
      set D : ℝ := (1 + (L : ℝ) * (M + K_G)) * T
      have hD_lim : Tendsto (fun n ↦ D * ε n) atTop (𝓝 0) := by
        simpa only [mul_zero] using hε_zero.const_mul D
      filter_upwards [hD_lim.eventually (gt_mem_nhds hδ)] with n hn
      rw [dist_eq_norm]
      have hi1 : IntervalIntegrable (v n) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hv_int n).mono_set (Icc_subset_Icc_right ht.2))
      have hi2 : IntervalIntegrable (fun s ↦ f (η s)) volume 0 t :=
        (hfη_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans_lt ?_
      have hpt_le : ∀ᵐ s ∂volume.restrict (Icc 0 t),
          ‖v n s - f (η s)‖ ≤ (1 + (L : ℝ) * (M + K_G)) * ε n := by
        have hne_t : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne_t] with s hs hst
        have hsI : s ∈ Ico 0 T := ⟨hs.1, (hs.2.lt_of_ne hst).trans_le ht.2⟩
        have hsC : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        have h1 := herr n s hsI
        have h2 : ‖f (z n s) - f (η s)‖ ≤ (L : ℝ) * ‖z n s - η s‖ := by
          simpa only [dist_eq_norm] using
            hLip.dist_le_mul (z n s) (hzball n s hsC) (η s) (hη_ball s hsC)
        have h3 : ‖z n s - η s‖ ≤ M * ε n + K_G * ε n := by
          have htri' := dist_triangle (z n s) (γ n s) (η s)
          have hz_le := hzγ n s hsC
          have hη_le := hη_unif n s hsC
          simp only [dist_eq_norm] at htri' hz_le hη_le
          linarith
        have htri : ‖v n s - f (η s)‖ ≤ ‖v n s - f (z n s)‖ + ‖f (z n s) - f (η s)‖ := by
          simpa only [sub_add_sub_cancel] using
            norm_add_le (v n s - f (z n s)) (f (z n s) - f (η s))
        nlinarith [L.coe_nonneg]
      have hmono := intervalIntegral.integral_mono_ae_restrict ht.1 (hi1.sub hi2).norm
        intervalIntegrable_const hpt_le
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      have hK_nn : 0 ≤ K_G := by dsimp only [K_G]; positivity
      have hle_T : t * ((1 + (L : ℝ) * (M + K_G)) * ε n) ≤ D * ε n := by
        dsimp only [D]
        have hfac : 0 ≤ (1 + (L : ℝ) * (M + K_G)) * ε n := by positivity
        have hmul := mul_le_mul_of_nonneg_right ht.2 hfac
        linarith
      exact (hmono.trans hle_T).trans_lt hn
    have hγ_eq_r : Tendsto (fun n ↦ γ n t) atTop (𝓝 (x₀ + ∫ s in (0 : ℝ)..t, f (η s))) :=
      hlim_r.congr fun n ↦ (hv_eq n t ht).symm
    exact tendsto_nhds_unique (hη_lim t ht) hγ_eq_r
  refine ⟨T, hT_pos, η, hη0, hη_mem, hη_int, fun t ht ↦ ?_⟩
  have hI : IntervalIntegrable (fun s ↦ f (η s)) volume 0 t :=
    (hfη_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  let g : ℝ → E := IccExtend hT_pos.le (fun s : Icc 0 T ↦ f (η s.1))
  have hg_cont : Continuous g := by
    have hsub : Continuous (fun s : Icc 0 T ↦ f (η s.1)) :=
      hfη_cont.comp_continuous continuous_subtype_val fun s ↦ s.2
    exact hsub.comp (continuous_projIcc (h := hT_pos.le))
  have hg_eq : EqOn g (fun s ↦ f (η s)) (Icc 0 T) := fun s hs ↦
    IccExtend_of_mem hT_pos.le (fun s : Icc 0 T ↦ f (η s.1)) hs
  have hderiv : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, g r) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  have hderiv' : HasDerivWithinAt (fun s ↦ x₀ + ∫ r in (0 : ℝ)..s, g r) (f (η t)) (Icc 0 T) t := by
    have hgt : g t = f (η t) := hg_eq ht
    rw [← hgt]
    exact ((hasDerivAt_const t x₀).add hderiv).hasDerivWithinAt.congr_deriv (zero_add _)
  refine hderiv'.congr (fun s hs ↦ ?_) ?_
  · rw [hη_int s hs]; congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hs.1] at hr
    exact (hg_eq ⟨hr.1, hr.2.trans hs.2⟩).symm
  · rw [hη_int t ht]; congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht.1] at hr
    exact (hg_eq ⟨hr.1, hr.2.trans ht.2⟩).symm

/-- **Exact Nagumo tangency criterion on arbitrary real Banach spaces.**
For a globally Lipschitz field `f` on ANY real Banach space `E` (no properness, no finite
dimension, no convexity!), a closed set `K` is forward invariant under the constructed global
flow `ODE.globalLipschitzFlow hf` iff `f x ∈ posTangentConeAt K x` for all `x ∈ K`.
This upgrades `ODE.globalLipschitzFlow_nagumo_iff` from proper normed spaces to arbitrary
real Banach spaces.
Adapted from [martin1973] (differs from the local viability statement by characterizing
global forward invariance for globally Lipschitz ODE flows). -/
@[main_result, cite martin1973 "Differential equations on closed subsets of a Banach space"
  (relation := adapted)]
theorem globalLipschitzFlow_nagumo_iff_banach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsClosed K) {L : NNReal} {f : E → E} (hf : LipschitzWith L f) :
    IsForwardInvariant (globalLipschitzFlow hf) K ↔
      ∀ x ∈ K, f x ∈ posTangentConeAt K x := by
  refine ⟨globalLipschitzFlow_tangent_of_forwardInvariant hf, ?_⟩
  intro htan T hT x₀ hx₀
  by_cases hT0 : T = 0
  · subst hT0; simpa only [(globalLipschitzFlow hf).map_zero_apply] using hx₀
  have hT_pos : 0 < T := hT.lt_of_ne' hT0
  -- Show the set of times in `[0, T]` where the flow stays in `K` is all of `[0, T]`.
  let A : Set ℝ := {t ∈ Icc 0 T | ∀ s ∈ Icc 0 t, globalLipschitzFlow hf s x₀ ∈ K}
  have hA_ne : A.Nonempty := ⟨0, ⟨le_rfl, hT_pos.le⟩, fun s hs ↦ by
    have hs0 : s = 0 := le_antisymm hs.2 hs.1; rw [hs0]
    simpa only [(globalLipschitzFlow hf).map_zero_apply] using hx₀⟩
  have hA_bdd : BddAbove A := ⟨T, fun _ ht ↦ ht.1.2⟩
  set tstar : ℝ := sSup A
  have htstar_Icc : tstar ∈ Icc 0 T :=
    ⟨le_csSup hA_bdd hA_ne.choose_spec |> fun h ↦ hA_ne.choose_spec.1.1.trans h,
      csSup_le hA_ne fun _ ht ↦ ht.1.2⟩
  have htstar_mem : ∀ s ∈ Icc 0 tstar, globalLipschitzFlow hf s x₀ ∈ K := by
    intro s hs
    rcases hs.2.eq_or_lt with rfl | hslt
    · -- Closedness of K + continuity of the flow.
      have hseq : ∀ n : ℕ, ∃ t ∈ A, tstar - 1 / ((n : ℝ) + 1) < t := fun n ↦
        exists_lt_of_lt_csSup hA_ne (sub_lt_self tstar (by positivity))
      choose t htA htgt using hseq
      have ht_lim : Tendsto t atTop (𝓝 tstar) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (by simpa only [sub_zero] using
            tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
          tendsto_const_nhds (.of_forall fun n ↦ (htgt n).le)
          (.of_forall fun n ↦ le_csSup hA_bdd (htA n))
      have hcont : Continuous (fun r ↦ globalLipschitzFlow hf r x₀) :=
        continuous_iff_continuousAt.mpr fun r ↦
          (globalLipschitzFlow_isIntegralCurve hf x₀ r).continuousAt
      exact hK.mem_of_tendsto (hcont.tendsto tstar |>.comp ht_lim)
        (.of_forall fun n ↦ (htA n).2 (t n) (right_mem_Icc.mpr (htA n).1.1))
    · obtain ⟨t, htA, hst⟩ := exists_lt_of_lt_csSup hA_ne hslt
      exact htA.2 s ⟨hs.1, hst.le⟩
  have htstar_eq : tstar = T := by
    by_contra hne
    have hlt : tstar < T := htstar_Icc.2.lt_of_ne hne
    set y₀ : E := globalLipschitzFlow hf tstar x₀
    have hy₀ : y₀ ∈ K := htstar_mem tstar (right_mem_Icc.mpr htstar_Icc.1)
    obtain ⟨δ, hδ_pos, η, hη0, hηK, hη_int, hη_der⟩ :=
      exists_local_viable_ode_of_lipschitz hK hy₀ (r := 1) zero_lt_one
        hf.lipschitzOnWith (fun x hx ↦ htan x hx.1)
    have hη_cont : ContinuousOn η (Icc 0 δ) := fun s hs ↦ (hη_der s hs).continuousWithinAt
    have hη_eq : ∀ s ∈ Icc 0 δ, η s = globalLipschitzFlow hf s y₀ := by
      have hflow_cont : Continuous (fun u ↦ globalLipschitzFlow hf u y₀) :=
        continuous_iff_continuousAt.mpr fun r ↦
          (globalLipschitzFlow_isIntegralCurve hf y₀ r).continuousAt
      have hflow_int : ∀ s ∈ Icc 0 δ,
          globalLipschitzFlow hf s y₀ =
            y₀ + ∫ u in (0 : ℝ)..s, f (globalLipschitzFlow hf u y₀) := by
        intro s _
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ ↦ globalLipschitzFlow_isIntegralCurve hf y₀ u)
          ((hf.continuous.comp hflow_cont).intervalIntegrable 0 s)
        rw [hftc, (globalLipschitzFlow hf).map_zero_apply, add_sub_cancel]
      have hI_diff : ∀ s ∈ Icc 0 δ,
          ‖η s - globalLipschitzFlow hf s y₀‖ ≤
            0 + ∫ u in (0 : ℝ)..s, (L : ℝ) * ‖η u - globalLipschitzFlow hf u y₀‖ := by
        intro s hs
        rw [zero_add, hη_int s hs, hflow_int s hs, add_sub_add_left_eq_sub]
        have hi1 : IntervalIntegrable (fun u ↦ f (η u)) volume 0 s :=
          ((hf.continuous.comp_continuousOn hη_cont).mono
            (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
        have hi2 : IntervalIntegrable (fun u ↦ f (globalLipschitzFlow hf u y₀)) volume 0 s :=
          (hf.continuous.comp hflow_cont).intervalIntegrable 0 s
        rw [← intervalIntegral.integral_sub hi1 hi2]
        refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
        have hi_r : IntervalIntegrable (fun u ↦ (L : ℝ) * ‖η u - globalLipschitzFlow hf u y₀‖)
            volume 0 s :=
          (((hη_cont.sub hflow_cont.continuousOn).norm.mono
            (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1).const_mul (L : ℝ)
        exact intervalIntegral.integral_mono_on hs.1 (hi1.sub hi2).norm hi_r fun u _ ↦ by
          simpa only [dist_eq_norm] using hf.dist_le_mul (η u) (globalLipschitzFlow hf u y₀)
      have hh := le_mul_exp_integral_of_le_add_integral_mul_l1
        (u := fun s ↦ ‖η s - globalLipschitzFlow hf s y₀‖) (k := fun _ ↦ (L : ℝ))
        (hη_cont.sub hflow_cont.continuousOn).norm
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (ae_of_all _ fun _ ↦ L.coe_nonneg) hI_diff
      intro s hs
      have h0 := hh s hs
      rw [zero_mul] at h0
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    set t_ext : ℝ := min T (tstar + δ)
    have hflow_add (a b : ℝ) (x : E) :
        globalLipschitzFlow hf (a + b) x = globalLipschitzFlow hf a (globalLipschitzFlow hf b x) :=
      (globalLipschitzFlow hf).map_add a b x
    have htext_mem : t_ext ∈ A := by
      refine ⟨⟨htstar_Icc.1.trans (le_min hlt.le (by linarith)), min_le_left _ _⟩, fun s hs ↦ ?_⟩
      by_cases hst : s ≤ tstar
      · exact htstar_mem s ⟨hs.1, hst⟩
      · have hs' : s - tstar ∈ Icc 0 δ := ⟨by linarith, by linarith [hs.2.trans (min_le_right _ _)]⟩
        have heq : globalLipschitzFlow hf s x₀ = globalLipschitzFlow hf (s - tstar) y₀ := by
          conv_lhs => rw [show s = (s - tstar) + tstar by ring]
          exact hflow_add (s - tstar) tstar x₀
        rw [heq, ← hη_eq (s - tstar) hs']
        exact hηK (s - tstar) hs'
    have hgt : tstar < t_ext := lt_min hlt (by linarith)
    exact (not_le_of_gt hgt) (le_csSup hA_bdd htext_mem)
  exact htstar_mem T ⟨hT_pos.le, htstar_eq.symm.le⟩

/-- Boundary-only Nagumo tangency criterion on arbitrary real Banach spaces. -/
theorem globalLipschitzFlow_nagumo_frontier_iff_banach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsClosed K) {L : NNReal} {f : E → E} (hf : LipschitzWith L f) :
    IsForwardInvariant (globalLipschitzFlow hf) K ↔
      ∀ x ∈ frontier K, f x ∈ posTangentConeAt K x :=
  (globalLipschitzFlow_nagumo_iff_banach hK hf).trans
    (forall_mem_posTangentConeAt_iff_frontier hK f)


end ODE
