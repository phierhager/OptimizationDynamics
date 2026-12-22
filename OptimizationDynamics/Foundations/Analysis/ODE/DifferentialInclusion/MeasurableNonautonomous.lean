/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.SupportWeakL1
import OptimizationDynamics.Foundations.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Algebra.Order.Ring.Star
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory
import OptimizationDynamics.Foundations.MeasureTheory.Integral.IntegrableSelections
import OptimizationDynamics.Meta.Provenance

/-!
# Measurable nonautonomous differential inclusions (`3.07`)

Constructs actual forward absolutely continuous solutions for time-measurable, state-upper-
hemicontinuous differential inclusions `x'(t) ∈ F(t, x(t))` with `L¹` linear state growth:
1. `IsCaratheodoryInclusionOn H a b F k`: separable real Hilbert space `H` with Effros-measurable
   time dependence, nonempty closed convex fibers, weakly upper-semicontinuous support function in
   state, and `L¹` linear growth `‖v‖ ≤ k t * (1 + ‖x‖)`.
2. `exists_hilbert_measurable_inclusion_solution` (`[aubin1984]`): finite-interval AC existence
   with exponential `L¹`-Grönwall envelope.
3. `exists_global_hilbert_measurable_inclusion_solution` (`[aubin1984]`): global forward
   continuation on `[a, ∞)` under `L¹_loc` linear growth.
4. `exists_measurable_nonautonomous_inclusion_solution` (`[aubin1984]`): arbitrary
   finite-dimensional real normed-space specialization under ordinary `UpperHemicontinuous`
   fibers (no weak-to-weak hypothesis required).
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ODE

section HilbertMeasurableInclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Carathéodory–Marchaud regularity for a time-measurable differential inclusion
`x'(t) ∈ F(t, x(t))` on `[a, b]` in a separable real Hilbert space `H`. -/
structure IsCaratheodoryInclusionOn (a b : ℝ) (F : ℝ → H → Set H) (k : ℝ → ℝ) : Prop where
  le : a ≤ b
  integrableOn_bound : IntegrableOn k (Icc a b)
  ae_nonneg : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t
  nonempty : ∀ t x, (F t x).Nonempty
  isClosed : ∀ t x, IsClosed (F t x)
  convex : ∀ t x, Convex ℝ (F t x)
  effrosMeasurable : ∀ x, OptimizationDynamics.Correspondence.IsEffrosMeasurable (fun t ↦ F t x)
  ae_linearGrowth : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x v, v ∈ F t x → ‖v‖ ≤ k t * (1 + ‖x‖)
  ae_weak_usc_support : ∀ᵐ t ∂volume.restrict (Icc a b),
    ∀ (x : H) (u : ℕ → H) (p : StrongDual ℝ H),
      Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H x)) →
      limsup (fun n ↦ supportFun (F t (u n)) p) atTop ≤ supportFun (F t x) p

private lemma build_euler_step [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H] {a b : ℝ} {F : ℝ → H → Set H} {k : ℝ → ℝ}
    (hF : IsCaratheodoryInclusionOn a b F k) {n : ℕ} (hn : 0 < n) (x₀ : H) :
    ∃ (x v : ℝ → H) (τ : ℝ → ℝ),
      x a = x₀ ∧
      (∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, v s) ∧
      AEStronglyMeasurable v (volume.restrict (Icc a b)) ∧
      IntegrableOn v (Icc a b) ∧
      (∀ t ∈ Icc a b, τ t ∈ Icc a b ∧ 0 ≤ t - τ t ∧ t - τ t ≤ (b - a) / n) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), v t ∈ F t (x (τ t))) ∧
      (∀ t ∈ Icc a b, ‖x t‖ + 1 ≤ (‖x₀‖ + 1) * Real.exp (∫ s in a..t, k s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b),
        ‖v t‖ ≤ k t * ((‖x₀‖ + 1) * Real.exp (∫ s in a..b, k s))) ∧
      (∀ p : StrongDual ℝ H,
        AEStronglyMeasurable (fun t ↦ supportFun (F t (x (τ t))) p)
          (volume.restrict (Icc a b))) := by
  let h : ℝ := (b - a) / n
  have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hF.le) (by positivity)
  let tgrid : ℕ → ℝ := fun j ↦ a + (j : ℝ) * h
  have hgrid_mem : ∀ j ≤ n, tgrid j ∈ Icc a b := fun j hj ↦ by
    refine ⟨by dsimp only [tgrid]; nlinarith [hh_nn], ?_⟩
    dsimp only [tgrid]
    have hle : (j : ℝ) * h ≤ (n : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh_nn
    have hnh : (n : ℝ) * h = b - a := mul_div_cancel₀ (b - a) (by exact_mod_cast hn.ne')
    linarith
  have hstep_sel : ∀ (j : ℕ) (z : H), ∃ w : ℝ → H,
      Measurable w ∧
      IntegrableOn w (Icc (tgrid j) (tgrid (j + 1))) ∧
      (j < n → ∀ᵐ t ∂volume.restrict (Icc (tgrid j) (tgrid (j + 1))), w t ∈ F t z) := by
    intro j z
    by_cases hj : j < n
    · have hsub : Icc (tgrid j) (tgrid (j + 1)) ⊆ Icc a b :=
        Icc_subset_Icc (hgrid_mem j hj.le).1 (hgrid_mem (j + 1) hj).2
      have h_ib : OptimizationDynamics.Correspondence.IsIntegrablyBounded
          (volume.restrict (Icc (tgrid j) (tgrid (j + 1)))) (fun t ↦ F t z) := by
        refine OptimizationDynamics.Correspondence.isIntegrablyBounded_of_bound
          (b := fun t ↦ k t * (1 + ‖z‖)) ((hF.integrableOn_bound.mono_set hsub).mul_const _) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hF.ae_linearGrowth] with t ht
        exact fun v hv ↦ ht z v hv
      obtain ⟨w, hw_m, hw_int, hw_mem⟩ :=
        OptimizationDynamics.Correspondence.exists_measurable_integrable_selection
          (fun t ↦ hF.isClosed t z) (fun t ↦ hF.nonempty t z) (hF.effrosMeasurable z) h_ib
      exact ⟨w, hw_m, hw_int, fun _ ↦ Eventually.of_forall hw_mem⟩
    · exact ⟨fun _ ↦ 0, measurable_const, continuousOn_const.integrableOn_Icc,
        fun h ↦ (hj h).elim⟩
  let build : ℕ → H × (ℕ → ℝ → H) :=
    Nat.rec (x₀, fun _ _ ↦ 0) fun j prev ↦
      let w := (hstep_sel j prev.1).choose
      let z_next := prev.1 + ∫ s in tgrid j..tgrid (j + 1), w s
      (z_next, Function.update prev.2 j w)
  let zseq : ℕ → H := fun j ↦ (build j).1
  let wseq : ℕ → ℝ → H := fun j ↦ (build (j + 1)).2 j
  have hw_spec : ∀ j < n, Measurable (wseq j) ∧
      IntegrableOn (wseq j) (Icc (tgrid j) (tgrid (j + 1))) ∧
      (∀ᵐ t ∂volume.restrict (Icc (tgrid j) (tgrid (j + 1))), wseq j t ∈ F t (zseq j)) := by
    intro j hj
    have heq : wseq j = (hstep_sel j (zseq j)).choose := by
      change Function.update (build j).2 j (hstep_sel j (build j).1).choose j = _
      exact Function.update_self _ _ _
    rw [heq]
    have hspec := (hstep_sel j (zseq j)).choose_spec
    exact ⟨hspec.1, hspec.2.1, hspec.2.2 hj⟩
  have hz_step : ∀ j, zseq (j + 1) = zseq j + ∫ s in tgrid j..tgrid (j + 1), wseq j s := fun j ↦ by
    have heq : wseq j = (hstep_sel j (build j).1).choose := by
      change Function.update (build j).2 j (hstep_sel j (build j).1).choose j = _
      exact Function.update_self _ _ _
    change (build j).1 + ∫ s in tgrid j..tgrid (j + 1), (hstep_sel j (build j).1).choose s = _
    rw [← heq]
  let cell : ℕ → Set ℝ := fun j ↦
    if j + 1 = n then Icc (tgrid j) (tgrid (j + 1)) else Ico (tgrid j) (tgrid (j + 1))
  have hcell_meas : ∀ j, MeasurableSet (cell j) := fun j ↦ by
    dsimp only [cell]; split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]
  have hcell_sub : ∀ j < n, cell j ⊆ Icc (tgrid j) (tgrid (j + 1)) := fun j _ ↦ by
    dsimp only [cell]; split_ifs <;> [exact Subset.rfl; exact Ico_subset_Icc_self]
  have hcell_disj : ∀ i j, i ≠ j → i < n → j < n → Disjoint (cell i) (cell j) := by
    intro i j hij hi hj
    rw [Set.disjoint_left]
    intro t hti htj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hi_lt : t < tgrid (i + 1) := by
        dsimp only [cell] at hti; simp only [show ¬(i + 1 = n) by omega, ↓reduceIte] at hti
        exact hti.2
      have hj_ge : tgrid j ≤ t := (hcell_sub j hj htj).1
      have h_ord : tgrid (i + 1) ≤ tgrid j := by
        dsimp only [tgrid]; push_cast
        have : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
        nlinarith [hh_nn]
      linarith
    · have hj_lt : t < tgrid (j + 1) := by
        dsimp only [cell] at htj; simp only [show ¬(j + 1 = n) by omega, ↓reduceIte] at htj
        exact htj.2
      have hi_ge : tgrid i ≤ t := (hcell_sub i hi hti).1
      have h_ord : tgrid (j + 1) ≤ tgrid i := by
        dsimp only [tgrid]; push_cast
        have : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
        nlinarith [hh_nn]
      linarith
  have hcell_cover : ∀ t ∈ Icc a b, ∃ j < n, t ∈ cell j := by
    intro t ht
    by_cases htb : t = b
    · refine ⟨n - 1, by omega, ?_⟩
      dsimp only [cell]; simp only [show n - 1 + 1 = n by omega, ↓reduceIte]
      refine ⟨htb ▸ (hgrid_mem (n - 1) (by omega)).2, ?_⟩
      have heq : tgrid n = b := by
        dsimp only [tgrid]; rw [mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]; ring
      rw [heq, htb]
    · have ht_lt : t < b := lt_of_le_of_ne ht.2 htb
      have hba : a < b := lt_of_le_of_lt ht.1 ht_lt
      have hh_pos : 0 < h := div_pos (sub_pos.mpr hba) (by positivity)
      let j := ⌊(t - a) / h⌋₊
      have hj_lt : j < n := by
        have h1 : (t - a) / h < (n : ℝ) := by
          rw [div_lt_iff₀ hh_pos]
          have hnh : (n : ℝ) * h = b - a := mul_div_cancel₀ (b - a) (by exact_mod_cast hn.ne')
          linarith
        exact (Nat.floor_lt (div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le)).mpr h1
      have hj_lo : tgrid j ≤ t := by
        dsimp only [tgrid]
        have := (le_div_iff₀ hh_pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le))
        linarith
      have hj_hi : t < tgrid (j + 1) := by
        dsimp only [tgrid]
        have := (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one ((t - a) / h))
        push_cast; linarith
      refine ⟨j, hj_lt, ?_⟩
      dsimp only [cell]; split_ifs
      · exact ⟨hj_lo, hj_hi.le⟩
      · exact ⟨hj_lo, hj_hi⟩
  let v : ℝ → H := fun t ↦ ∑ j ∈ Finset.range n, (cell j).indicator (wseq j) t
  let τ : ℝ → ℝ := fun t ↦ ∑ j ∈ Finset.range n, (cell j).indicator (fun _ ↦ tgrid j) t
  let x : ℝ → H := fun t ↦ x₀ + ∫ s in a..t, v s
  have hv_on_cell : ∀ j < n, ∀ t ∈ cell j, v t = wseq j t := fun j hj t ht ↦ by
    dsimp only [v]
    rw [Finset.sum_eq_single j]
    · simp [ht]
    · intro i hi hij
      exact indicator_of_notMem
        (Set.disjoint_right.mp (hcell_disj i j hij (Finset.mem_range.mp hi) hj) ht) _
    · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
  have hτ_on_cell : ∀ j < n, ∀ t ∈ cell j, τ t = tgrid j := fun j hj t ht ↦ by
    dsimp only [τ]
    rw [Finset.sum_eq_single j]
    · simp [ht]
    · intro i hi hij
      exact indicator_of_notMem
        (Set.disjoint_right.mp (hcell_disj i j hij (Finset.mem_range.mp hi) hj) ht) _
    · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Icc a b)) :=
    Finset.aestronglyMeasurable_fun_sum _ fun j hj ↦
      ((hw_spec j (Finset.mem_range.mp hj)).1.aestronglyMeasurable).indicator (hcell_meas j)
  have hv_int : IntegrableOn v (Icc a b) := by
    refine integrable_finsetSum _ fun j hj ↦ ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have h_i : IntegrableOn (wseq j) (cell j) := (hw_spec j hjn).2.1.mono_set (hcell_sub j hjn)
    exact ((integrable_indicator_iff (hcell_meas j)).mpr h_i).mono_measure Measure.restrict_le_self
  have hgrid_le : ∀ j < n, tgrid j ≤ tgrid (j + 1) := fun j _ ↦ by
    dsimp only [tgrid]; push_cast; linarith [hh_nn]
  have hx_at_grid : ∀ j ≤ n, x (tgrid j) = zseq j := by
    intro j hj
    induction j with
    | zero => simp [x, tgrid, zseq, build]
    | succ j ih =>
      have hjn : j < n := by omega
      have h1 : x (tgrid (j + 1)) = x (tgrid j) + ∫ s in tgrid j..tgrid (j + 1), v s := by
        dsimp only [x]
        rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le (hgrid_mem j hjn.le).1).mpr
            (hv_int.mono_set (Icc_subset_Icc_right (hgrid_mem j hjn.le).2)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le (hgrid_le j hjn)).mpr
            (hv_int.mono_set (Icc_subset_Icc (hgrid_mem j hjn.le).1 (hgrid_mem (j + 1) hj).2)))]
      rw [h1, ih hjn.le, hz_step j]
      congr 1
      rw [intervalIntegral.integral_of_le (hgrid_le j hjn),
        intervalIntegral.integral_of_le (hgrid_le j hjn)]
      refine integral_congr_ae ?_
      have hne_end : ∀ᵐ s : ℝ, s ≠ tgrid (j + 1) := by simp [ae_iff, measure_singleton]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne_end]
        with s hs hne
      have hs_cell : s ∈ cell j := by
        dsimp only [cell]; split_ifs
        · exact ⟨hs.1.le, hs.2⟩
        · exact ⟨hs.1.le, hs.2.lt_of_ne hne⟩
      exact hv_on_cell j hjn s hs_cell
  have hτ_spec : ∀ t ∈ Icc a b, τ t ∈ Icc a b ∧ 0 ≤ t - τ t ∧ t - τ t ≤ h := by
    intro t ht
    obtain ⟨j, hjn, htc⟩ := hcell_cover t ht
    rw [hτ_on_cell j hjn t htc]
    have hmem := hcell_sub j hjn htc
    refine ⟨hgrid_mem j hjn.le, sub_nonneg.mpr hmem.1, ?_⟩
    have : tgrid (j + 1) - tgrid j = h := by dsimp only [tgrid]; push_cast; ring
    linarith [hmem.2]
  have hv_mem : ∀ᵐ t ∂volume.restrict (Icc a b), v t ∈ F t (x (τ t)) := by
    have h_each : ∀ j ∈ Finset.range n,
        ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ cell j → v t ∈ F t (x (τ t)) := by
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have hsub := hcell_sub j hjn
      have h_ae := (ae_restrict_iff' measurableSet_Icc).mp (hw_spec j hjn).2.2
      filter_upwards [ae_restrict_of_ae h_ae] with t ht htc
      rw [hv_on_cell j hjn t htc, hτ_on_cell j hjn t htc, hx_at_grid j hjn.le]
      exact ht (hsub htc)
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr
        (fun j hj ↦ h_each j hj), ae_restrict_mem measurableSet_Icc] with t ht ht_ab
    obtain ⟨j, hjn, htc⟩ := hcell_cover t ht_ab
    exact ht j (Finset.mem_range.mpr hjn) htc
  let u : ℝ → ℝ := fun t ↦ sSup ((fun r ↦ ‖x r‖ + 1) '' Icc a t)
  have hx_cont : ContinuousOn x (Icc a b) := by
    have h_ii : IntervalIntegrable v volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hF.le).mpr hv_int
    have h_ac := h_ii.absolutelyContinuousOnInterval_intervalIntegral_banach
      (c := a) left_mem_uIcc
    exact continuousOn_const.add (uIcc_of_le hF.le ▸ h_ac.continuousOn)
  have hu_bdd : ∀ t ∈ Icc a b, BddAbove ((fun r ↦ ‖x r‖ + 1) '' Icc a t) := fun t ht ↦
    (isCompact_Icc.image_of_continuousOn
      ((hx_cont.mono (Icc_subset_Icc_right ht.2)).norm.add continuousOn_const)).bddAbove
  have hu_le_sup : ∀ t ∈ Icc a b, ‖x t‖ + 1 ≤ u t := fun t ht ↦
    le_csSup (hu_bdd t ht) ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩
  have hu_cont : ContinuousOn u (Icc a b) := by
    have h_nc : ContinuousOn (fun r ↦ ‖x r‖ + 1) (Icc a b) := hx_cont.norm.add continuousOn_const
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous h_nc) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
    rw [Real.dist_eq] at hst ⊢
    rcases le_total s t with hle | hle
    · have h_sub : u s ≤ u t := csSup_le_csSup (hu_bdd t ht) ⟨_, ⟨a, ⟨le_rfl, hs.1⟩, rfl⟩⟩
        (image_mono (Icc_subset_Icc_right hle))
      have h_hi : u t ≤ u s + ε / 2 := by
        refine csSup_le ⟨_, ⟨a, ⟨le_rfl, ht.1⟩, rfl⟩⟩ ?_
        rintro _ ⟨r, hr, rfl⟩
        by_cases hrs : r ≤ s
        · linarith [le_csSup (hu_bdd s hs) ⟨r, ⟨hr.1, hrs⟩, rfl⟩]
        · have hrs' : s ≤ r := le_of_not_ge hrs
          have hdist : dist r s < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrs')]
            have hst' := abs_lt.mp hst
            linarith [hr.2]
          have hdiff := hδ_uc r ⟨hr.1, hr.2.trans ht.2⟩ s hs hdist
          rw [Real.dist_eq, abs_lt] at hdiff
          have hle_s : ‖x s‖ + 1 ≤ u s := le_csSup (hu_bdd s hs) ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩
          linarith
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · have h_sub : u t ≤ u s := csSup_le_csSup (hu_bdd s hs) ⟨_, ⟨a, ⟨le_rfl, ht.1⟩, rfl⟩⟩
        (image_mono (Icc_subset_Icc_right hle))
      have h_hi : u s ≤ u t + ε / 2 := by
        refine csSup_le ⟨_, ⟨a, ⟨le_rfl, hs.1⟩, rfl⟩⟩ ?_
        rintro _ ⟨r, hr, rfl⟩
        by_cases hrt : r ≤ t
        · linarith [le_csSup (hu_bdd t ht) ⟨r, ⟨hr.1, hrt⟩, rfl⟩]
        · have hrt' : t ≤ r := le_of_not_ge hrt
          have hdist : dist r t < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrt')]
            have hst' := abs_lt.mp hst
            linarith [hr.2]
          have hdiff := hδ_uc r ⟨hr.1, hr.2.trans hs.2⟩ t ht hdist
          rw [Real.dist_eq, abs_lt] at hdiff
          have hle_t : ‖x t‖ + 1 ≤ u t := le_csSup (hu_bdd t ht) ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩
          linarith
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hu_gronwall : ∀ t ∈ Icc a b, u t ≤ (‖x₀‖ + 1) + ∫ s in a..t, k s * u s := by
    intro t ht
    refine csSup_le ⟨_, ⟨a, ⟨le_rfl, ht.1⟩, rfl⟩⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    have hr_ab : r ∈ Icc a b := ⟨hr.1, hr.2.trans ht.2⟩
    have h_v_int_r : IntegrableOn v (Icc a r) := hv_int.mono_set (Icc_subset_Icc_right hr_ab.2)
    have h_ku_int_t : IntegrableOn (fun s ↦ k s * u s) (Icc a t) := by
      have hbdd_u := (isCompact_Icc.image_of_continuousOn
        (hu_cont.mono (Icc_subset_Icc_right ht.2))).bddAbove
      obtain ⟨M, hM⟩ := hbdd_u
      refine Integrable.mono
        ((hF.integrableOn_bound.mono_set (Icc_subset_Icc_right ht.2)).mul_const (max M 0))
        (((hF.integrableOn_bound.mono_set (Icc_subset_Icc_right ht.2)).aestronglyMeasurable).mul
          ((hu_cont.mono (Icc_subset_Icc_right ht.2)).aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hF.ae_nonneg,
        ae_restrict_mem measurableSet_Icc] with s hks hs
      have hu_nn : 0 ≤ u s := (by positivity : (0 : ℝ) ≤ ‖x s‖ + 1).trans
        (hu_le_sup s ⟨hs.1, hs.2.trans ht.2⟩)
      rw [Real.norm_of_nonneg (mul_nonneg hks hu_nn),
        Real.norm_of_nonneg (mul_nonneg hks (le_max_right M 0))]
      exact mul_le_mul_of_nonneg_left ((hM ⟨s, hs, rfl⟩).trans (le_max_left M 0)) hks
    have h_v_norm : ∫ s in a..r, ‖v s‖ ≤ ∫ s in a..t, k s * u s := by
      have h1 : ∫ s in a..r, ‖v s‖ ≤ ∫ s in a..r, k s * u s := by
        rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
        refine integral_mono_ae
          ((h_v_int_r.mono_set Ioc_subset_Icc_self).norm)
          (h_ku_int_t.mono_set fun s hs ↦ ⟨hs.1.le, hs.2.trans hr.2⟩) ?_
        have hsub_r : Ioc a r ⊆ Icc a b := fun s hs ↦ ⟨hs.1.le, hs.2.trans hr_ab.2⟩
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_r hv_mem,
          ae_restrict_of_ae_restrict_of_subset hsub_r hF.ae_linearGrowth,
          ae_restrict_of_ae_restrict_of_subset hsub_r hF.ae_nonneg,
          ae_restrict_mem measurableSet_Ioc] with s hvs hlin hks hs
        have hs_ab : s ∈ Icc a b := hsub_r hs
        have hτs := hτ_spec s hs_ab
        have h_u_ge : ‖x (τ s)‖ + 1 ≤ u s :=
          le_csSup (hu_bdd s hs_ab) ⟨τ s, ⟨hτs.1.1, by linarith [hτs.2.1]⟩, rfl⟩
        exact (hlin _ _ hvs).trans (by
          rw [add_comm 1 ‖x (τ s)‖]
          exact mul_le_mul_of_nonneg_left h_u_ge hks)
      have h2 : ∫ s in a..r, k s * u s ≤ ∫ s in a..t, k s * u s := by
        have h_add := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            (h_ku_int_t.mono_set (Icc_subset_Icc_right hr.2)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
            (h_ku_int_t.mono_set (Icc_subset_Icc_left hr.1)))
        have h_nn : 0 ≤ ∫ s in r..t, k s * u s := by
          rw [intervalIntegral.integral_of_le hr.2]
          refine integral_nonneg_of_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (show Ioc r t ⊆ Icc a b from fun s hs ↦ ⟨hr.1.trans hs.1.le, hs.2.trans ht.2⟩)
            hF.ae_nonneg, ae_restrict_mem measurableSet_Ioc] with s hks hs
          exact mul_nonneg hks ((by positivity : (0 : ℝ) ≤ ‖x s‖ + 1).trans
            (hu_le_sup s ⟨hr.1.trans hs.1.le, hs.2.trans ht.2⟩))
        linarith
      exact h1.trans h2
    calc ‖x r‖ + 1 = ‖x₀ + ∫ s in a..r, v s‖ + 1 := rfl
      _ ≤ (‖x₀‖ + ‖∫ s in a..r, v s‖) + 1 := by linarith [norm_add_le x₀ (∫ s in a..r, v s)]
      _ ≤ (‖x₀‖ + 1) + ∫ s in a..r, ‖v s‖ := by
          have hni := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := v) hr.1
          linarith
      _ ≤ (‖x₀‖ + 1) + ∫ s in a..t, k s * u s := by linarith
  have h_env : ∀ t ∈ Icc a b, ‖x t‖ + 1 ≤ (‖x₀‖ + 1) * Real.exp (∫ s in a..t, k s) := fun t ht ↦
    (hu_le_sup t ht).trans (le_mul_exp_integral_of_le_add_integral_mul_l1
      hu_cont hF.integrableOn_bound hF.ae_nonneg hu_gronwall t ht)
  have h_k_mono : ∀ t ∈ Icc a b, ∫ s in a..t, k s ≤ ∫ s in a..b, k s := fun t ht ↦ by
    have h_add := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hF.integrableOn_bound.mono_set (Icc_subset_Icc_right ht.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hF.integrableOn_bound.mono_set (Icc_subset_Icc_left ht.1)))
    have h_nn : 0 ≤ ∫ s in t..b, k s := by
      rw [intervalIntegral.integral_of_le ht.2]
      exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset
        (show Ioc t b ⊆ Icc a b from fun s hs ↦ ⟨ht.1.trans hs.1.le, hs.2⟩) hF.ae_nonneg)
    linarith
  have hv_env : ∀ᵐ t ∂volume.restrict (Icc a b),
      ‖v t‖ ≤ k t * ((‖x₀‖ + 1) * Real.exp (∫ s in a..b, k s)) := by
    filter_upwards [hv_mem, hF.ae_linearGrowth, hF.ae_nonneg, ae_restrict_mem measurableSet_Icc]
      with t hvt hlin hkt ht_ab
    have hτt := (hτ_spec t ht_ab).1
    have h_xt := (h_env (τ t) hτt).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (h_k_mono (τ t) hτt)) (by positivity))
    exact (hlin _ _ hvt).trans (by
      rw [add_comm 1 ‖x (τ t)‖]; exact mul_le_mul_of_nonneg_left h_xt hkt)
  have hsup_meas : ∀ p : StrongDual ℝ H,
      AEStronglyMeasurable (fun t ↦ supportFun (F t (x (τ t))) p) (volume.restrict (Icc a b)) := by
    intro p
    have h_eq : ∀ t ∈ Icc a b,
        supportFun (F t (x (τ t))) p =
        ∑ j ∈ Finset.range n, (cell j).indicator (fun s ↦ supportFun (F s (zseq j)) p) t := by
      intro t ht
      obtain ⟨j, hjn, htc⟩ := hcell_cover t ht
      rw [hτ_on_cell j hjn t htc, hx_at_grid j hjn.le, Finset.sum_eq_single j]
      · simp [htc]
      · intro i hi hij
        exact indicator_of_notMem (Set.disjoint_right.mp
          (hcell_disj i j hij (Finset.mem_range.mp hi) hjn) htc) _
      · intro hnot; exact absurd (Finset.mem_range.mpr hjn) hnot
    refine (Finset.aestronglyMeasurable_fun_sum (Finset.range n)
      (f := fun j s ↦ (cell j).indicator (fun r ↦ supportFun (F r (zseq j)) p) s)
      fun j _ ↦ ?_).congr ?_
    · have hbdd_j : ∀ᵐ s ∂volume.restrict (Icc a b), IsBounded (F s (zseq j)) :=
        hF.ae_linearGrowth.mono fun s hs ↦ isBounded_closedBall.subset fun u hu ↦
          mem_closedBall.mpr (by rw [dist_zero_right]; exact hs (zseq j) u hu)
      exact (aemeasurable_supportFun_of_isEffrosMeasurable
        (fun s ↦ hF.nonempty s (zseq j)) (fun s ↦ hF.isClosed s (zseq j))
        (hF.effrosMeasurable (zseq j)) hbdd_j p).aestronglyMeasurable.indicator (hcell_meas j)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (h_eq t ht).symm
  exact ⟨x, v, τ, by simp [x], fun t _ ↦ rfl, hv_meas, hv_int, hτ_spec, hv_mem, h_env, hv_env,
    hsup_meas⟩

private lemma exists_hilbert_measurable_inclusion_solution_aux [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {a b : ℝ} {F : ℝ → H → Set H}
    {k : ℝ → ℝ} (hF : IsCaratheodoryInclusionOn a b F k) (x₀ : H) :
    ∃ (γ w : ℝ → H), γ a = x₀ ∧
      IntegrableOn w (Icc a b) ∧
      (∀ t ∈ Icc a b, γ t = x₀ + ∫ s in a..t, w s) ∧
      AbsolutelyContinuousOnInterval γ a b ∧
      (∀ t ∈ Icc a b, ‖γ t‖ + 1 ≤ (‖x₀‖ + 1) * Real.exp (∫ s in a..t, k s)) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), ∃ v, HasDerivAt γ v t ∧ v ∈ F t (γ t) := by
  let R : ℝ := (‖x₀‖ + 1) * Real.exp (∫ s in a..b, k s)
  let m : ℝ → ℝ := fun t ↦ k t * R
  have hm_int : IntegrableOn m (Icc a b) := hF.integrableOn_bound.mul_const R
  have hm_nn : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ m t := by
    filter_upwards [hF.ae_nonneg] with t hkt; exact mul_nonneg hkt (by positivity)
  choose x v τ hx_init hx_eq hv_meas hv_int hτ_spec hv_mem hx_env hv_env hsup_meas using
    fun n : ℕ ↦ build_euler_step hF (Nat.succ_pos n) x₀
  obtain ⟨w, φ, hφ, hw_int, hw_bd, hweak⟩ :=
    exists_subseq_weakL1_hilbert hF.le hm_int hm_nn hv_meas hv_env
  let γ : ℝ → H := fun t ↦ x₀ + ∫ s in a..t, w s
  have hγ_weak : ∀ t ∈ Icc a b,
      Tendsto (fun j ↦ toWeakSpace ℝ H (x (φ j) t)) atTop (𝓝 (toWeakSpace ℝ H (γ t))) := by
    intro t ht
    rw [tendsto_toWeakSpace_iff]
    intro p
    let z : H := (InnerProductSpace.toDual ℝ H).symm p
    have hz : ∀ u : H, p u = ⟪z, u⟫ := fun u ↦ by
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
        LinearIsometryEquiv.apply_symm_apply]
    let g : ℝ → H := (Icc a t).indicator (fun _ ↦ z)
    have hlim := hweak g (aestronglyMeasurable_const.indicator measurableSet_Icc)
      ⟨‖z‖, Eventually.of_forall fun s ↦ by by_cases hs : s ∈ Icc a t <;> simp [g, hs]⟩
    have h_eq_fn : ∀ (u : ℝ → H), ∫ s in a..b, ⟪g s, u s⟫ = ∫ s in a..t, p (u s) := fun u ↦ by
      rw [intervalIntegral.integral_of_le hF.le, intervalIntegral.integral_of_le ht.1,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Icc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
      congr 1; ext s
      by_cases hs : s ∈ Icc a t
      · simp [g, hs, hz, show s ∈ Icc a b from ⟨hs.1, hs.2.trans ht.2⟩]
      · simp [g, hs]
    have h_px_j : ∀ j, p (x (φ j) t) = p x₀ + ∫ s in a..t, p (v (φ j) s) := fun j ↦ by
      rw [hx_eq (φ j) t ht, map_add]
      congr 1
      exact (p.intervalIntegral_comp_comm ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hv_int (φ j)).mono_set (Icc_subset_Icc_right ht.2)))).symm
    have h_px_w : p (γ t) = p x₀ + ∫ s in a..t, p (w s) := by
      dsimp only [γ]; rw [map_add]
      congr 1
      exact (p.intervalIntegral_comp_comm ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hw_int.mono_set (Icc_subset_Icc_right ht.2)))).symm
    simpa only [h_px_j, h_px_w, h_eq_fn] using tendsto_const_nhds.add hlim
  have hτ_diff_zero : ∀ t ∈ Icc a b,
      Tendsto (fun j ↦ ‖x (φ j) (τ (φ j) t) - x (φ j) t‖) atTop (𝓝 0) := by
    intro t ht
    let M : ℝ → ℝ := fun r ↦ ∫ s in a..r, m s
    have hM_ac := ((intervalIntegrable_iff_integrableOn_Icc_of_le hF.le).mpr hm_int)
      |>.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
    have hM_uc := isCompact_Icc.uniformContinuousOn_of_continuous
      (uIcc_of_le hF.le ▸ hM_ac.continuousOn)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hM_uc ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨N, fun j hj ↦ ?_⟩
    have hτ := hτ_spec (φ j) t ht
    have h_step_lt : (b - a) / ((φ j + 1 : ℕ) : ℝ) < δ := by
      have hpos : (0 : ℝ) < ((φ j + 1 : ℕ) : ℝ) := by positivity
      have hge : (N : ℝ) < ((φ j + 1 : ℕ) : ℝ) := by
        exact_mod_cast (lt_of_le_of_lt (hj.trans (hφ.id_le j)) (Nat.lt_succ_self _))
      have := (div_lt_iff₀ hδ).mp (hN.trans hge)
      exact (div_lt_iff₀ hpos).mpr (by linarith)
    have h_dist : dist (τ (φ j) t) t < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hτ.2.1]
      exact hτ.2.2.trans_lt h_step_lt
    have h_M_diff := hδ_uc (τ (φ j) t) hτ.1 t ht h_dist
    rw [Real.dist_eq] at h_M_diff
    have h_norm_le : ‖x (φ j) (τ (φ j) t) - x (φ j) t‖ ≤ M t - M (τ (φ j) t) := by
      have h_sub_x : x (φ j) t - x (φ j) (τ (φ j) t) = ∫ s in τ (φ j) t..t, v (φ j) s := by
        rw [hx_eq (φ j) t ht, hx_eq (φ j) (τ (φ j) t) hτ.1, add_sub_add_left_eq_sub]
        have h_add := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1.1).mpr
            ((hv_int (φ j)).mono_set (Icc_subset_Icc_right hτ.1.2)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hτ.2.1])).mpr
            ((hv_int (φ j)).mono_set (Icc_subset_Icc hτ.1.1 ht.2)))
        exact (eq_sub_of_add_eq' h_add).symm
      rw [norm_sub_rev, h_sub_x]
      calc ‖∫ s in τ (φ j) t..t, v (φ j) s‖
          ≤ ∫ s in τ (φ j) t..t, ‖v (φ j) s‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith [hτ.2.1])
        _ ≤ ∫ s in τ (φ j) t..t, m s := by
            rw [intervalIntegral.integral_of_le (by linarith [hτ.2.1]),
              intervalIntegral.integral_of_le (by linarith [hτ.2.1])]
            exact integral_mono_ae
              (((hv_int (φ j)).mono_set fun s hs ↦ ⟨hτ.1.1.trans hs.1.le, hs.2.trans ht.2⟩).norm)
              (hm_int.mono_set fun s hs ↦ ⟨hτ.1.1.trans hs.1.le, hs.2.trans ht.2⟩)
              (ae_restrict_of_ae_restrict_of_subset
                (show Ioc (τ (φ j) t) t ⊆ Icc a b from
                  fun s hs ↦ ⟨hτ.1.1.trans hs.1.le, hs.2.trans ht.2⟩) (hv_env (φ j)))
        _ = M t - M (τ (φ j) t) := by
            dsimp only [M]
            have h_add := intervalIntegral.integral_add_adjacent_intervals
              ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1.1).mpr
                (hm_int.mono_set (Icc_subset_Icc_right hτ.1.2)))
              ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hτ.2.1])).mpr
                (hm_int.mono_set (Icc_subset_Icc hτ.1.1 ht.2)))
            linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    linarith [(abs_lt.mp h_M_diff).1]
  have hτ_weak : ∀ t ∈ Icc a b,
      Tendsto (fun j ↦ toWeakSpace ℝ H (x (φ j) (τ (φ j) t))) atTop
        (𝓝 (toWeakSpace ℝ H (γ t))) := by
    intro t ht
    rw [tendsto_toWeakSpace_iff]
    intro p
    have h1 := (tendsto_toWeakSpace_iff.mp (hγ_weak t ht)) p
    have h2 : Tendsto (fun j ↦ p (x (φ j) (τ (φ j) t) - x (φ j) t)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j ↦ p.le_opNorm _) (by
        simpa using (hτ_diff_zero t ht).const_mul ‖p‖)
    simpa [map_sub] using h2.add h1
  have h_ae_le_sup : ∀ p : StrongDual ℝ H,
      ∀ᵐ t ∂volume.restrict (Icc a b), p (w t) ≤ supportFun (F t (γ t)) p := by
    intro p
    let fseq : ℕ → ℝ → ℝ := fun j t ↦ supportFun (F t (x (φ j) (τ (φ j) t))) p
    let gsup : ℝ → ℝ := fun t ↦ limsup (fun j ↦ fseq j t) atTop
    have hf_bd : ∀ j, ∀ᵐ t ∂volume.restrict (Icc a b), |fseq j t| ≤ ‖p‖ * m t := by
      intro j
      filter_upwards [hF.ae_linearGrowth, hF.ae_nonneg, ae_restrict_mem measurableSet_Icc]
        with t hlin hkt ht
      have hτt := (hτ_spec (φ j) t ht).1
      have hxt : 1 + ‖x (φ j) (τ (φ j) t)‖ ≤ R := by
        have h_km : ∫ s in a..τ (φ j) t, k s ≤ ∫ s in a..b, k s := by
          have h_add := intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hτt.1).mpr
              (hF.integrableOn_bound.mono_set (Icc_subset_Icc_right hτt.2)))
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hτt.2).mpr
              (hF.integrableOn_bound.mono_set (Icc_subset_Icc_left hτt.1)))
          have h_nn : 0 ≤ ∫ s in τ (φ j) t..b, k s := by
            rw [intervalIntegral.integral_of_le hτt.2]
            exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset
              (show Ioc (τ (φ j) t) b ⊆ Icc a b from
                fun s hs ↦ ⟨hτt.1.trans hs.1.le, hs.2⟩) hF.ae_nonneg)
          linarith
        linarith [(hx_env (φ j) (τ (φ j) t) hτt).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_km) (by positivity))]
      exact abs_supportFun_le_of_norm_le (hF.nonempty t _) fun v hv ↦
        (hlin _ _ hv).trans (by dsimp only [m]; exact mul_le_mul_of_nonneg_left hxt hkt)
    have hf_int : ∀ j, IntegrableOn (fseq j) (Icc a b) := fun j ↦
      Integrable.mono (hm_int.const_mul ‖p‖) (hsup_meas (φ j) p) (by
        filter_upwards [hf_bd j, hm_nn] with t ht hnn
        rwa [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (norm_nonneg p) hnn)])
    have hgsup_meas : AEStronglyMeasurable gsup (volume.restrict (Icc a b)) :=
      (AEMeasurable.limsup fun j ↦ (hsup_meas (φ j) p).aemeasurable).aestronglyMeasurable
    have hgsup_bd : ∀ᵐ t ∂volume.restrict (Icc a b), |gsup t| ≤ ‖p‖ * m t := by
      filter_upwards [ae_all_iff.mpr hf_bd] with t ht
      have hlo_b : IsBoundedUnder (· ≥ ·) atTop (fun j ↦ fseq j t) :=
        ⟨-(‖p‖ * m t), by simpa only [eventually_map] using
          Eventually.of_forall fun j ↦ (abs_le.mp (ht j)).1⟩
      have hhi_b : IsBoundedUnder (· ≤ ·) atTop (fun j ↦ fseq j t) :=
        ⟨‖p‖ * m t, by simpa only [eventually_map] using
          Eventually.of_forall fun j ↦ (abs_le.mp (ht j)).2⟩
      exact abs_le.mpr
        ⟨le_limsup_of_frequently_le (Frequently.of_forall fun j ↦ (abs_le.mp (ht j)).1) hhi_b,
         limsup_le_of_le hlo_b.isCoboundedUnder_le
           (Eventually.of_forall fun j ↦ (abs_le.mp (ht j)).2)⟩
    have hgsup_int : IntegrableOn gsup (Icc a b) :=
      Integrable.mono (hm_int.const_mul ‖p‖) hgsup_meas (by
        filter_upwards [hgsup_bd, hm_nn] with t ht hnn
        rwa [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (norm_nonneg p) hnn)])
    have hpw_int : Integrable (fun t ↦ p (w t)) (volume.restrict (Icc a b)) :=
      Integrable.mono (hm_int.const_mul ‖p‖)
        (p.continuous.comp_aestronglyMeasurable hw_int.aestronglyMeasurable) (by
          filter_upwards [hw_bd, hm_nn] with t ht hnn
          calc ‖p (w t)‖ ≤ ‖p‖ * ‖w t‖ := p.le_opNorm _
            _ ≤ ‖p‖ * m t := mul_le_mul_of_nonneg_left ht (norm_nonneg p)
            _ = ‖‖p‖ * m t‖ := (Real.norm_of_nonneg (mul_nonneg (norm_nonneg p) hnn)).symm)
    let z : H := (InnerProductSpace.toDual ℝ H).symm p
    have hz : ∀ u : H, p u = ⟪z, u⟫ := fun u ↦ by
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
        LinearIsometryEquiv.apply_symm_apply]
    have h_set_le : ∀ A : Set ℝ, MeasurableSet A →
        ∫ t in A, p (w t) ∂(volume.restrict (Icc a b)) ≤
        ∫ t in A, gsup t ∂(volume.restrict (Icc a b)) := by
      intro A hA
      have h_lhs : Tendsto (fun j ↦ ∫ t in A, p (v (φ j) t) ∂(volume.restrict (Icc a b))) atTop
          (𝓝 (∫ t in A, p (w t) ∂(volume.restrict (Icc a b)))) := by
        let gA : ℝ → H := A.indicator (fun _ ↦ z)
        have h := hweak gA (aestronglyMeasurable_const.indicator hA)
          ⟨‖z‖, Eventually.of_forall fun s ↦ by by_cases hs : s ∈ A <;> simp [gA, hs]⟩
        have h_eq_A : ∀ (u : ℝ → H), ∫ s in a..b, ⟪gA s, u s⟫ =
            ∫ s in A, p (u s) ∂(volume.restrict (Icc a b)) := fun u ↦ by
          rw [intervalIntegral.integral_of_le hF.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← MeasureTheory.integral_indicator hA]
          congr 1; ext s; by_cases hs : s ∈ A <;> simp [gA, hs, hz]
        simpa only [h_eq_A] using h
      have h_pw : ∀ j,
          ∫ t in A, p (v (φ j) t) ∂(volume.restrict (Icc a b)) ≤
          ∫ t in A, fseq j t ∂(volume.restrict (Icc a b)) := fun j ↦ by
        have h_ae_ab : ∀ᵐ t ∂volume.restrict (Icc a b), p (v (φ j) t) ≤ fseq j t := by
          filter_upwards [hv_mem (φ j), hF.ae_linearGrowth] with t hvt hlin
          exact le_supportFun (isBounded_closedBall.subset fun u hu ↦
            mem_closedBall.mpr (by rw [dist_zero_right]; exact hlin _ _ hu)) hvt
        have h_int_pv : Integrable (fun t ↦ p (v (φ j) t)) (volume.restrict (Icc a b)) :=
          (hm_int.const_mul ‖p‖).mono'
            (p.continuous.comp_aestronglyMeasurable (hv_meas (φ j))) (by
              filter_upwards [hv_env (φ j)] with t ht
              exact (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg p)))
        have hleA : (volume.restrict (Icc a b)).restrict A ≤ volume.restrict (Icc a b) :=
          Measure.restrict_le_self
        exact integral_mono_ae (Integrable.mono_measure h_int_pv hleA)
          (Integrable.mono_measure (hf_int j) hleA)
          (ae_mono hleA h_ae_ab)
      have h_fatou : limsup (fun j ↦ ∫ t in A, fseq j t ∂(volume.restrict (Icc a b))) atTop ≤
          ∫ t in A, gsup t ∂(volume.restrict (Icc a b)) := by
        have hleA : (volume.restrict (Icc a b)).restrict A ≤ volume.restrict (Icc a b) :=
          Measure.restrict_le_self
        exact limsup_integral_le_integral_limsup
          (Integrable.mono_measure (hm_int.const_mul ‖p‖) hleA)
          (fun j ↦ Integrable.mono_measure (hf_int j) hleA)
          (fun j ↦ ae_mono hleA (hf_bd j))
      have h_lim_le : ∫ t in A, p (w t) ∂(volume.restrict (Icc a b)) ≤
          limsup (fun j ↦ ∫ t in A, fseq j t ∂(volume.restrict (Icc a b))) atTop := by
        have h_hi_f : IsBoundedUnder (· ≤ ·) atTop
            (fun j ↦ ∫ t in A, fseq j t ∂(volume.restrict (Icc a b))) := by
          refine ⟨∫ t in A, ‖p‖ * m t ∂(volume.restrict (Icc a b)), ?_⟩
          simp only [eventually_map]
          refine Eventually.of_forall fun j ↦ ?_
          have hleA : (volume.restrict (Icc a b)).restrict A ≤ volume.restrict (Icc a b) :=
            Measure.restrict_le_self
          exact integral_mono_ae (Integrable.mono_measure (hf_int j) hleA)
            (Integrable.mono_measure (hm_int.const_mul ‖p‖) hleA)
            (ae_mono hleA ((hf_bd j).mono fun _ ht ↦ (abs_le.mp ht).2))
        rw [← h_lhs.limsup_eq]
        exact limsup_le_limsup (Eventually.of_forall h_pw) h_lhs.isCoboundedUnder_le h_hi_f
      exact h_lim_le.trans h_fatou
    have h_ae_sub : ∀ᵐ t ∂volume.restrict (Icc a b), p (w t) ≤ gsup t := by
      let μ₀ := volume.restrict (Icc a b)
      have h_diff_int : Integrable (fun t ↦ p (w t) - gsup t) μ₀ := hpw_int.sub hgsup_int
      by_contra hnot
      have hpos_set : μ₀ {t | gsup t < p (w t)} ≠ 0 := fun h0 ↦ hnot (by
        have h0' : μ₀ {t | ¬p (w t) ≤ gsup t} = 0 := by
          simpa only [not_le] using h0
        exact ae_iff.mpr h0')
      let S_pos : Set ℝ := {t | 0 < p (w t) - gsup t}
      have h_null_m : NullMeasurableSet S_pos μ₀ :=
        h_diff_int.aestronglyMeasurable.aemeasurable.nullMeasurable measurableSet_Ioi
      obtain ⟨B, hB_sub, hB_meas, hB_ae⟩ := h_null_m.exists_measurable_subset_ae_eq
      have hB_pos : 0 < μ₀ B := by
        rw [measure_congr hB_ae]
        exact pos_iff_ne_zero.mpr (by
          rwa [show S_pos = {t | gsup t < p (w t)} by ext t; simp [S_pos, sub_pos]])
      have hB_ae_pos : ∀ᵐ t ∂μ₀.restrict B, 0 < p (w t) - gsup t := by
        filter_upwards [ae_restrict_mem hB_meas] with t ht
        exact hB_sub ht
      have h_int_pos : 0 < ∫ t in B, (p (w t) - gsup t) ∂μ₀ := by
        rw [integral_pos_iff_support_of_nonneg_ae (hB_ae_pos.mono fun _ ht ↦ ht.le)
          (h_diff_int.mono_measure Measure.restrict_le_self)]
        have h_sup_eq : (μ₀.restrict B) (Function.support fun t ↦ p (w t) - gsup t) =
            (μ₀.restrict B) univ := by
          refine measure_congr ?_
          filter_upwards [hB_ae_pos] with t ht; simp [ht.ne']
        rw [h_sup_eq, Measure.restrict_apply_univ]; exact hB_pos
      have h_int_le : ∫ t in B, (p (w t) - gsup t) ∂μ₀ ≤ 0 := by
        have hleB : μ₀.restrict B ≤ μ₀ := Measure.restrict_le_self
        rw [integral_sub (Integrable.mono_measure hpw_int hleB)
          (Integrable.mono_measure hgsup_int hleB)]
        linarith [h_set_le B hB_meas]
      linarith
    filter_upwards [h_ae_sub, hF.ae_weak_usc_support, ae_restrict_mem measurableSet_Icc]
      with t hle husc ht_ab
    exact hle.trans (husc (γ t) (fun j ↦ x (φ j) (τ (φ j) t)) p (hτ_weak t ht_ab))
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense H
  let D : Set (StrongDual ℝ H) := (InnerProductSpace.toDual ℝ H) '' D₀
  have hD_cnt : D.Countable := hD₀_cnt.image _
  have hD_dense : Dense D := (InnerProductSpace.toDual ℝ H).surjective.denseRange.dense_image
    (InnerProductSpace.toDual ℝ H).continuous hD₀_dense
  have hw_in_F : ∀ᵐ t ∂volume.restrict (Icc a b), w t ∈ F t (γ t) := by
    have h_all : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ p ∈ D, p (w t) ≤ supportFun (F t (γ t)) p :=
      (ae_ball_iff hD_cnt).mpr fun p _ ↦ h_ae_le_sup p
    filter_upwards [h_all, hF.ae_linearGrowth] with t ht hlin
    have hbdd_t : IsBounded (F t (γ t)) := isBounded_closedBall.subset fun u hu ↦
      mem_closedBall.mpr (by rw [dist_zero_right]; exact hlin (γ t) u hu)
    exact mem_of_forall_dense_le_supportFun (hF.nonempty t (γ t)) (hF.isClosed t (γ t))
      (hF.convex t (γ t)) hbdd_t hD_dense ht
  have hγ_ac : AbsolutelyContinuousOnInterval γ a b :=
    ((LipschitzWith.const x₀).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hF.le).mpr hw_int)
        |>.absolutelyContinuousOnInterval_intervalIntegral_banach (c := a) left_mem_uIcc)
  have hγ_der : ∀ᵐ t ∂volume.restrict (Icc a b), ∃ v, HasDerivAt γ v t ∧ v ∈ F t (γ t) := by
    have h_ae_d := ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := γ) hF.le hw_int).mpr fun t _ ↦ by
        dsimp only [γ]; rw [intervalIntegral.integral_same, add_zero]).2
    filter_upwards [h_ae_d, hw_in_F] with t hd hv
    exact ⟨w t, hd, hv⟩
  have hγ_env : ∀ t ∈ Icc a b, ‖γ t‖ + 1 ≤ (‖x₀‖ + 1) * Real.exp (∫ s in a..t, k s) := by
    intro t ht
    have h_hi_b : IsBoundedUnder (· ≤ ·) atTop (fun j ↦ ‖x (φ j) t‖) :=
      ⟨(‖x₀‖ + 1) * Real.exp (∫ s in a..t, k s) - 1, by
        simpa only [eventually_map] using
          Eventually.of_forall fun j ↦ by linarith [hx_env (φ j) t ht]⟩
    have h_lo_b : IsBoundedUnder (· ≥ ·) atTop (fun j ↦ ‖x (φ j) t‖) :=
      ⟨0, by simpa only [eventually_map] using Eventually.of_forall fun j ↦ norm_nonneg _⟩
    have h_le : ‖γ t‖ ≤ liminf (fun j ↦ ‖x (φ j) t‖) atTop := by
      have h_norm_w : ∀ p : StrongDual ℝ H, ‖p‖ ≤ 1 →
          p (γ t) ≤ liminf (fun j ↦ ‖x (φ j) t‖) atTop := fun p hp ↦ by
        have hlim := (tendsto_toWeakSpace_iff.mp (hγ_weak t ht)) p
        have h_ev : ∀ j, p (x (φ j) t) ≤ ‖x (φ j) t‖ := fun j ↦
          (le_abs_self _).trans ((p.le_opNorm _).trans
            (by nlinarith [norm_nonneg (x (φ j) t)]))
        have h_lo_p : IsBoundedUnder (· ≥ ·) atTop (fun j ↦ p (x (φ j) t)) :=
          ⟨-R, by
            simp only [eventually_map]
            refine Eventually.of_forall fun j ↦ ?_
            have h_op := p.le_opNorm (x (φ j) t)
            have h_km : ∫ s in a..t, k s ≤ ∫ s in a..b, k s := by
              have h_add := intervalIntegral.integral_add_adjacent_intervals
                ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
                  (hF.integrableOn_bound.mono_set (Icc_subset_Icc_right ht.2)))
                ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
                  (hF.integrableOn_bound.mono_set (Icc_subset_Icc_left ht.1)))
              have h_nn : 0 ≤ ∫ s in t..b, k s := by
                rw [intervalIntegral.integral_of_le ht.2]
                exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset
                  (show Ioc t b ⊆ Icc a b from fun s hs ↦ ⟨ht.1.trans hs.1.le, hs.2⟩) hF.ae_nonneg)
              linarith
            have hxn : ‖x (φ j) t‖ ≤ R := by
              linarith [(hx_env (φ j) t ht).trans
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_km) (by positivity))]
            have habs : |p (x (φ j) t)| ≤ R := by
              calc |p (x (φ j) t)| = ‖p (x (φ j) t)‖ := rfl
                _ ≤ ‖p‖ * ‖x (φ j) t‖ := h_op
                _ ≤ 1 * ‖x (φ j) t‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
                _ = ‖x (φ j) t‖ := one_mul _
                _ ≤ R := hxn
            exact (abs_le.mp habs).1⟩
        have h_le_liminf : liminf (fun j ↦ p (x (φ j) t)) atTop ≤
            liminf (fun j ↦ ‖x (φ j) t‖) atTop :=
          liminf_le_liminf (Eventually.of_forall h_ev) h_lo_p h_hi_b.isCoboundedUnder_ge
        rwa [hlim.liminf_eq] at h_le_liminf
      by_cases h0 : γ t = 0
      · rw [h0, norm_zero]
        exact le_liminf_of_le h_hi_b.isCoboundedUnder_ge
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
      · let p : StrongDual ℝ H := (‖γ t‖⁻¹ : ℝ) • InnerProductSpace.toDual ℝ H (γ t)
        have hp_norm : ‖p‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map,
            inv_mul_cancel₀ (norm_pos_iff.mpr h0).ne']
        have hp_val : p (γ t) = ‖γ t‖ := by
          dsimp only [p]
          rw [smul_apply, smul_eq_mul,
            InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq, sq,
            ← mul_assoc, inv_mul_cancel₀ (norm_pos_iff.mpr h0).ne', one_mul]
        rw [← hp_val]
        exact h_norm_w p hp_norm
    have h_bd : liminf (fun j ↦ ‖x (φ j) t‖) atTop ≤
        (‖x₀‖ + 1) * Real.exp (∫ s in a..t, k s) - 1 :=
      liminf_le_of_frequently_le
        (Frequently.of_forall fun j ↦ by linarith [hx_env (φ j) t ht]) h_lo_b
    linarith
  exact ⟨γ, w, by simp [γ], hw_int, fun _ _ ↦ rfl, hγ_ac, hγ_env, hγ_der⟩

/-- **Existence of forward solutions for time-measurable nonautonomous differential inclusions in
separable real Hilbert spaces** ([aubin1984]).
Given `IsCaratheodoryInclusionOn a b F k` (arbitrary `L¹` linear growth `k`, Effros-measurable in
time, nonempty closed convex fibers, weakly upper-semicontinuous support function in state),
constructs an actual `AbsolutelyContinuousOnInterval` curve `γ` with `γ a = x₀`, exponential
`L¹`-Grönwall envelope, and `HasDerivAt γ v t` with `v ∈ F t (γ t)` for a.e. `t ∈ [a, b]`. -/
@[main_result, cite aubin1984
  "Chapter 2, Section 2.1, Measurable nonautonomous differential inclusion existence"]
theorem exists_hilbert_measurable_inclusion_solution [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {a b : ℝ} {F : ℝ → H → Set H} {k : ℝ → ℝ}
    (hF : IsCaratheodoryInclusionOn a b F k) (x₀ : H) :
    ∃ γ : ℝ → H, γ a = x₀ ∧
      AbsolutelyContinuousOnInterval γ a b ∧
      (∀ t ∈ Icc a b, ‖γ t‖ + 1 ≤ (‖x₀‖ + 1) * Real.exp (∫ s in a..t, k s)) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), ∃ v, HasDerivAt γ v t ∧ v ∈ F t (γ t) := by
  obtain ⟨γ, _, h0, _, _, hAC, hEnv, hDer⟩ :=
    exists_hilbert_measurable_inclusion_solution_aux hF x₀
  exact ⟨γ, h0, hAC, hEnv, hDer⟩

/-- **Global forward existence for `L¹_loc` time-measurable differential inclusions in separable
real Hilbert spaces** ([aubin1984]). -/
@[main_result, cite aubin1984
  "Chapter 2, Section 2.1, Global continuation for measurable nonautonomous inclusions"]
theorem exists_global_hilbert_measurable_inclusion_solution [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {a : ℝ} {F : ℝ → H → Set H}
    {k : ℝ → ℝ} (hF : ∀ T ≥ a, IsCaratheodoryInclusionOn a T F k) (x₀ : H) :
    ∃ γ : ℝ → H, γ a = x₀ ∧
      (∀ T ≥ a, AbsolutelyContinuousOnInterval γ a T) ∧
      (∀ t ≥ a, ‖γ t‖ + 1 ≤ (‖x₀‖ + 1) * Real.exp (∫ s in a..t, k s)) ∧
      ∀ᵐ t ∂volume.restrict (Ici a), ∃ v, HasDerivAt γ v t ∧ v ∈ F t (γ t) := by
  have hunit : ∀ (n : ℕ) (z : H), ∃ (γ w : ℝ → H),
      γ (a + n) = z ∧
      IntegrableOn w (Icc (a + n) (a + (n + 1))) ∧
      (∀ t ∈ Icc (a + n) (a + (n + 1)), γ t = z + ∫ s in (a + n)..t, w s) ∧
      AbsolutelyContinuousOnInterval γ (a + n) (a + (n + 1)) ∧
      (∀ t ∈ Icc (a + n) (a + (n + 1)),
        ‖γ t‖ + 1 ≤ (‖z‖ + 1) * Real.exp (∫ s in (a + n)..t, k s)) ∧
      ∀ᵐ t ∂volume.restrict (Icc (a + n) (a + (n + 1))),
        ∃ v, HasDerivAt γ v t ∧ v ∈ F t (γ t) := by
    intro n z
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hF_full := hF (a + (n + 1)) (by linarith)
    have hsub : Icc (a + n) (a + (n + 1)) ⊆ Icc a (a + (n + 1)) :=
      Icc_subset_Icc (by linarith) le_rfl
    have hFn : IsCaratheodoryInclusionOn (a + n) (a + (n + 1)) F k :=
      { le := by linarith
        integrableOn_bound := hF_full.integrableOn_bound.mono_set hsub
        ae_nonneg := ae_restrict_of_ae_restrict_of_subset hsub hF_full.ae_nonneg
        nonempty := hF_full.nonempty
        isClosed := hF_full.isClosed
        convex := hF_full.convex
        effrosMeasurable := hF_full.effrosMeasurable
        ae_linearGrowth := ae_restrict_of_ae_restrict_of_subset hsub hF_full.ae_linearGrowth
        ae_weak_usc_support :=
          ae_restrict_of_ae_restrict_of_subset hsub hF_full.ae_weak_usc_support }
    exact exists_hilbert_measurable_inclusion_solution_aux hFn z
  let build : ℕ → H × (ℕ → (ℝ → H) × (ℝ → H)) :=
    Nat.rec (x₀, fun _ ↦ (fun _ ↦ 0, fun _ ↦ 0)) fun n prev ↦
      let γn := (hunit n prev.1).choose
      let wn := (hunit n prev.1).choose_spec.choose
      (γn (a + (n + 1)), Function.update prev.2 n (γn, wn))
  let zseq : ℕ → H := fun n ↦ (build n).1
  let seg : ℕ → ℝ → H := fun n ↦ ((build (n + 1)).2 n).1
  let dseg : ℕ → ℝ → H := fun n ↦ ((build (n + 1)).2 n).2
  have hseg_spec : ∀ n, seg n (a + n) = zseq n ∧
      IntegrableOn (dseg n) (Icc (a + n) (a + (n + 1))) ∧
      (∀ t ∈ Icc (a + n) (a + (n + 1)), seg n t = zseq n + ∫ s in (a + n)..t, dseg n s) ∧
      AbsolutelyContinuousOnInterval (seg n) (a + n) (a + (n + 1)) ∧
      (∀ t ∈ Icc (a + n) (a + (n + 1)),
        ‖seg n t‖ + 1 ≤ (‖zseq n‖ + 1) * Real.exp (∫ s in (a + n)..t, k s)) ∧
      ∀ᵐ t ∂volume.restrict (Icc (a + n) (a + (n + 1))),
        ∃ v, HasDerivAt (seg n) v t ∧ v ∈ F t (seg n t) := fun n ↦ by
    have heq1 : seg n = (hunit n (zseq n)).choose := by
      change (Function.update (build n).2 n
        ((hunit n (build n).1).choose, (hunit n (build n).1).choose_spec.choose) n).1 = _
      rw [Function.update_self]
    have heq2 : dseg n = (hunit n (zseq n)).choose_spec.choose := by
      change (Function.update (build n).2 n
        ((hunit n (build n).1).choose, (hunit n (build n).1).choose_spec.choose) n).2 = _
      rw [Function.update_self]
    rw [heq1, heq2]; exact (hunit n (zseq n)).choose_spec.choose_spec
  have hz_step : ∀ n, zseq (n + 1) = seg n (a + (n + 1)) := fun n ↦ by
    have heq1 : seg n = (hunit n (build n).1).choose := by
      change (Function.update (build n).2 n
        ((hunit n (build n).1).choose, (hunit n (build n).1).choose_spec.choose) n).1 = _
      rw [Function.update_self]
    change (hunit n (build n).1).choose (a + (n + 1)) = _; rw [← heq1]
  let γ : ℝ → H := fun t ↦ seg ⌊t - a⌋₊ t
  have hγ_on_Ico : ∀ n : ℕ, ∀ t ∈ Ico (a + n) (a + (n + 1)), γ t = seg n t := fun n t ht ↦ by
    have hfl : ⌊t - a⌋₊ = n :=
      (Nat.floor_eq_iff (by linarith [ht.1])).mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp [γ, hfl]
  have hγ_on_Icc : ∀ n : ℕ, ∀ t ∈ Icc (a + n) (a + (n + 1)), γ t = seg n t := fun n t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with heq | hlt
    · have hfl : ⌊t - a⌋₊ = n + 1 :=
        (Nat.floor_eq_iff (by linarith [ht.1])).mpr
          ⟨by push_cast; linarith [heq], by push_cast; linarith [heq]⟩
      simp only [γ, hfl]
      rw [heq, show a + (n + 1 : ℝ) = a + ((n + 1 : ℕ) : ℝ) by push_cast; ring,
        (hseg_spec (n + 1)).1, hz_step n]
      congr 1; push_cast; ring
    · exact hγ_on_Ico n t ⟨ht.1, hlt⟩
  have hγ_init : γ a = x₀ := by
    have h := hγ_on_Icc 0 a ⟨by simp, by norm_num⟩
    have h0 : seg 0 a = zseq 0 := by simpa using (hseg_spec 0).1
    exact h.trans (by simpa [zseq, build] using h0)
  have hγ_ac : ∀ T ≥ a, AbsolutelyContinuousOnInterval γ a T := by
    intro T hT
    let N : ℕ := ⌈T - a⌉₊
    let w_all : ℝ → H := fun s ↦
      ∑ j ∈ Finset.range N, (Ico (a + j) (a + (j + 1))).indicator (dseg j) s
    have hw_all_int : IntegrableOn w_all (Icc a (a + N)) := by
      refine integrable_finsetSum _ fun j _ ↦ ?_
      have hi : IntegrableOn (dseg j) (Ico (a + j) (a + (j + 1))) :=
        (hseg_spec j).2.1.mono_set Ico_subset_Icc_self
      exact ((integrable_indicator_iff measurableSet_Ico).mpr hi).mono_measure
        Measure.restrict_le_self
    have h_int_cell : ∀ j < N, ∀ t ∈ Icc (a + j) (a + (j + 1)),
        ∫ s in (a + j)..t, w_all s = ∫ s in (a + j)..t, dseg j s := by
      intro j hj t ht
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ s : ℝ, s ≠ a + (j + 1) := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with s hne_s hs
      rw [uIoc_of_le ht.1] at hs
      have hs_ico : s ∈ Ico (a + j) (a + (j + 1)) :=
        ⟨hs.1.le, lt_of_le_of_ne (hs.2.trans ht.2) hne_s⟩
      dsimp only [w_all]
      rw [Finset.sum_eq_single j]
      · simp [hs_ico]
      · intro i _ hij
        refine indicator_of_notMem (fun hi ↦ ?_) _
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
          linarith [hi.2, hs_ico.1]
        · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
          linarith [hs_ico.2, hi.1]
      · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
    have h_eq_node : ∀ m ≤ N, zseq m = x₀ + ∫ s in a..(a + m), w_all s := by
      intro m hm
      induction m with
      | zero => simp [zseq, build]
      | succ m ih =>
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have h_add := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : a ≤ a + (m : ℝ))).mpr
            (hw_all_int.mono_set (Icc_subset_Icc_right (by
              have : (m : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_succ_le hm)
              linarith))))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le
              (by linarith : a + (m : ℝ) ≤ a + (m + 1))).mpr
            (hw_all_int.mono_set (Icc_subset_Icc (by linarith) (by
              have : (m : ℝ) + 1 ≤ N := by exact_mod_cast hm
              linarith))))
        rw [hz_step m, (hseg_spec m).2.2.1 (a + (m + 1)) ⟨by linarith, le_rfl⟩,
          ih (Nat.le_of_succ_le hm), ← h_int_cell m hm (a + (m + 1)) ⟨by linarith, le_rfl⟩,
          add_assoc, h_add]
        push_cast; rfl
    have h_eq_int : ∀ t ∈ Icc a (a + N), γ t = x₀ + ∫ s in a..t, w_all s := by
      intro t ht
      by_cases ht_top : t = a + N
      · rw [ht_top]
        by_cases hN0 : N = 0
        · simp [hN0, hγ_init]
        · have hNm : N - 1 < N := by omega
          have hN_eq : ((N - 1 : ℕ) : ℝ) + 1 = N := by
            exact_mod_cast (show N - 1 + 1 = N by omega)
          have hmem : a + (N : ℝ) ∈ Icc (a + ((N - 1 : ℕ) : ℝ)) (a + (((N - 1 : ℕ) : ℝ) + 1)) :=
            ⟨by linarith, by linarith⟩
          rw [hγ_on_Icc (N - 1) (a + N) hmem, (hseg_spec (N - 1)).2.2.1 (a + N) hmem]
          have h1 := h_eq_node (N - 1) (by omega)
          have h2 := h_int_cell (N - 1) hNm (a + N) hmem
          have h_add := intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Icc_of_le
                (by linarith [Nat.cast_nonneg (α := ℝ) (N - 1)] : a ≤ a + ((N - 1 : ℕ) : ℝ))).mpr
              (hw_all_int.mono_set (Icc_subset_Icc_right (by
                have : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (show N - 1 ≤ N by omega)
                linarith))))
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hmem.1).mpr
              (hw_all_int.mono_set (Icc_subset_Icc
                (by linarith [Nat.cast_nonneg (α := ℝ) (N - 1)]) le_rfl)))
          rw [h1, ← h2, add_assoc, h_add]
      · have ht_lt : t < a + N := lt_of_le_of_ne ht.2 ht_top
        let j := ⌊t - a⌋₊
        have hj_lt : j < N := (Nat.floor_lt (sub_nonneg.mpr ht.1)).mpr (by linarith)
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have ht_mem : t ∈ Icc (a + j) (a + (j + 1)) :=
          ⟨by linarith [Nat.floor_le (sub_nonneg.mpr ht.1)],
           by linarith [Nat.lt_floor_add_one (t - a)]⟩
        rw [hγ_on_Icc j t ht_mem, (hseg_spec j).2.2.1 t ht_mem,
          h_eq_node j hj_lt.le, ← h_int_cell j hj_lt t ht_mem, add_assoc]
        have h_add := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : a ≤ a + (j : ℝ))).mpr
            (hw_all_int.mono_set (Icc_subset_Icc_right (by
              have : (j : ℝ) ≤ N := by exact_mod_cast hj_lt.le
              linarith))))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht_mem.1).mpr
            (hw_all_int.mono_set (Icc_subset_Icc (by linarith) ht.2)))
        rw [h_add]
    have h_ac_N : AbsolutelyContinuousOnInterval γ a (a + N) :=
      (((LipschitzWith.const x₀).lipschitzOnWith.absolutelyContinuousOnInterval).add
        (((intervalIntegrable_iff_integrableOn_Icc_of_le
            (by linarith [Nat.cast_nonneg (α := ℝ) N] : a ≤ a + (N : ℝ))).mpr hw_all_int)
          |>.absolutelyContinuousOnInterval_intervalIntegral_banach (c := a) left_mem_uIcc)).congr
        fun t ht ↦ (h_eq_int t
          (uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N] : a ≤ a + (N : ℝ)) ▸ ht)).symm
    have hT_le : T ≤ a + N := by linarith [Nat.le_ceil (T - a)]
    exact h_ac_N.mono (by
      rw [uIcc_of_le hT, uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N])]
      exact Icc_subset_Icc_right hT_le)
  have hγ_env_node : ∀ n : ℕ, ‖zseq n‖ + 1 ≤ (‖x₀‖ + 1) * Real.exp (∫ s in a..(a + n), k s) := by
    intro n
    induction n with
    | zero => simp [zseq, build]
    | succ n ih =>
      rw [hz_step n]
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1 := (hseg_spec n).2.2.2.2.1 (a + (n + 1)) ⟨by linarith, le_rfl⟩
      have h_add := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : a ≤ a + (n : ℝ))).mpr
          ((hF (a + (n + 1)) (by linarith)).integrableOn_bound.mono_set
            (Icc_subset_Icc_right (by linarith))))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le
            (by linarith : a + (n : ℝ) ≤ a + (n + 1))).mpr
          ((hF (a + (n + 1)) (by linarith)).integrableOn_bound.mono_set
            (Icc_subset_Icc_left (by linarith))))
      calc ‖seg n (a + (n + 1))‖ + 1
          ≤ (‖zseq n‖ + 1) * Real.exp (∫ s in (a + n)..(a + (n + 1)), k s) := h1
        _ ≤ ((‖x₀‖ + 1) * Real.exp (∫ s in a..(a + n), k s)) *
              Real.exp (∫ s in (a + n)..(a + (n + 1)), k s) :=
            mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
        _ = (‖x₀‖ + 1) * Real.exp (∫ s in a..(a + ((n + 1 : ℕ) : ℝ)), k s) := by
            rw [mul_assoc, ← Real.exp_add, h_add]; push_cast; rfl
  have hγ_env : ∀ t ≥ a, ‖γ t‖ + 1 ≤ (‖x₀‖ + 1) * Real.exp (∫ s in a..t, k s) := by
    intro t ht
    let n := ⌊t - a⌋₊
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have ht_mem : t ∈ Icc (a + n) (a + (n + 1)) :=
      ⟨by linarith [Nat.floor_le (sub_nonneg.mpr ht)],
       by linarith [Nat.lt_floor_add_one (t - a)]⟩
    rw [hγ_on_Icc n t ht_mem]
    have h1 := (hseg_spec n).2.2.2.2.1 t ht_mem
    have h_add := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : a ≤ a + (n : ℝ))).mpr
        ((hF (a + (n + 1)) (by linarith)).integrableOn_bound.mono_set
          (Icc_subset_Icc_right (by linarith [ht_mem.2]))))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht_mem.1).mpr
        ((hF (a + (n + 1)) (by linarith)).integrableOn_bound.mono_set
          (Icc_subset_Icc (by linarith) ht_mem.2)))
    calc ‖seg n t‖ + 1
        ≤ (‖zseq n‖ + 1) * Real.exp (∫ s in (a + n)..t, k s) := h1
      _ ≤ ((‖x₀‖ + 1) * Real.exp (∫ s in a..(a + n), k s)) * Real.exp (∫ s in (a + n)..t, k s) :=
          mul_le_mul_of_nonneg_right (hγ_env_node n) (Real.exp_pos _).le
      _ = (‖x₀‖ + 1) * Real.exp (∫ s in a..t, k s) := by
          rw [mul_assoc, ← Real.exp_add, h_add]
  have hγ_der : ∀ᵐ t ∂volume.restrict (Ici a), ∃ v, HasDerivAt γ v t ∧ v ∈ F t (γ t) := by
    have h_each : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioo (a + n) (a + (n + 1))),
        ∃ v, HasDerivAt γ v t ∧ v ∈ F t (γ t) := by
      intro n
      have h_sub := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (hseg_spec n).2.2.2.2.2
      filter_upwards [h_sub, ae_restrict_mem measurableSet_Ioo] with t ⟨v, hd, hv⟩ ht
      refine ⟨v, hd.congr_of_eventuallyEq ?_, by rwa [hγ_on_Icc n t (Ioo_subset_Icc_self ht)]⟩
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hγ_on_Icc n s (Ioo_subset_Icc_self hs)
    have h_cover : Ici a ⊆ (⋃ n : ℕ, Ioo (a + n) (a + (n + 1))) ∪ (⋃ n : ℕ, {a + (n : ℝ)}) := by
      intro t ht
      let n := ⌊t - a⌋₊
      have hlo : a + n ≤ t := by linarith [Nat.floor_le (sub_nonneg.mpr (mem_Ici.mp ht))]
      have hhi : t < a + (n + 1) := by linarith [Nat.lt_floor_add_one (t - a)]
      rcases eq_or_lt_of_le hlo with heq | hlt
      · exact Or.inr (mem_iUnion.mpr ⟨n, heq.symm⟩)
      · exact Or.inl (mem_iUnion.mpr ⟨n, hlt, hhi⟩)
    rw [ae_restrict_iff' measurableSet_Ici]
    have h_ae_all : ∀ᵐ t : ℝ, ∀ n : ℕ,
        t ∈ Ioo (a + n) (a + (n + 1)) → ∃ v, HasDerivAt γ v t ∧ v ∈ F t (γ t) :=
      ae_all_iff.mpr fun n ↦ (ae_restrict_iff' measurableSet_Ioo).mp (h_each n)
    have h_not_int : ∀ᵐ t : ℝ, ∀ n : ℕ, t ≠ a + (n : ℝ) :=
      ae_all_iff.mpr fun n ↦ by simp [ae_iff, measure_singleton]
    filter_upwards [h_ae_all, h_not_int] with t ht hne ht_a
    rcases h_cover ht_a with hioo | hnode
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hioo
      exact ht n hn
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hnode
      exact absurd hn (hne n)
  exact ⟨γ, hγ_init, hγ_ac, hγ_env, hγ_der⟩

end HilbertMeasurableInclusion

section FiniteDimMeasurableInclusion

/-- **Finite-dimensional measurable nonautonomous differential inclusion existence** ([aubin1984]).
In any finite-dimensional real normed space `E`, ordinary `UpperHemicontinuous` compact convex
fibers with Effros-measurable time dependence and `L¹` linear growth `‖v‖ ≤ k t * (1 + ‖x‖)` yield
actual forward absolutely continuous solutions without weak-to-weak continuity hypotheses. -/
@[main_result, cite aubin1984
  "Chapter 2, Section 2.1, Finite-dimensional measurable nonautonomous inclusion existence"]
theorem exists_measurable_nonautonomous_inclusion_solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} (hab : a ≤ b) {F : ℝ → E → Set E} {k : ℝ → ℝ}
    (hk_int : IntegrableOn k (Icc a b))
    (hk_nn : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t)
    (hne : ∀ t x, (F t x).Nonempty)
    (hconv : ∀ t x, Convex ℝ (F t x))
    (hcomp : ∀ t x, IsCompact (F t x))
    (hUHC : ∀ᵐ t ∂volume.restrict (Icc a b), UpperHemicontinuous (F t))
    (heff : ∀ x, OptimizationDynamics.Correspondence.IsEffrosMeasurable (fun t ↦ F t x))
    (hlin : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x v, v ∈ F t x → ‖v‖ ≤ k t * (1 + ‖x‖))
    (x₀ : E) :
    ∃ γ : ℝ → E, γ a = x₀ ∧
      AbsolutelyContinuousOnInterval γ a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), ∃ v, HasDerivAt γ v t ∧ v ∈ F t (γ t) := by
  let d := Module.finrank ℝ E
  let : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := borel (EuclideanSpace ℝ (Fin d))
  have : BorelSpace (EuclideanSpace ℝ (Fin d)) := ⟨rfl⟩
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearEquiv.ofFinrankEq E (EuclideanSpace ℝ (Fin d)) (by simp [d])).toContinuousLinearEquiv
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun t y ↦ e '' F t (e.symm y)
  let M : ℝ := max ‖(e : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ 1
  let N : ℝ := max ‖(e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ 1
  let k' : ℝ → ℝ := fun t ↦ k t * (M * N)
  have hF'_cara : IsCaratheodoryInclusionOn a b F' k' :=
    { le := hab
      integrableOn_bound := hk_int.mul_const (M * N)
      ae_nonneg := hk_nn.mono fun t ht ↦ mul_nonneg ht (by positivity)
      nonempty := fun t y ↦ (hne t (e.symm y)).image e
      isClosed := fun t y ↦ ((hcomp t (e.symm y)).image e.continuous).isClosed
      convex := fun t y ↦ (hconv t (e.symm y)).linear_image e.toLinearMap
      effrosMeasurable := fun y U hU ↦ by
        have h_eq : {t | (F' t y ∩ U).Nonempty} = {t | (F t (e.symm y) ∩ e ⁻¹' U).Nonempty} := by
          ext t; simp [F', Set.Nonempty]
        rw [h_eq]
        exact heff (e.symm y) (e ⁻¹' U) (hU.preimage e.continuous)
      ae_linearGrowth := by
        filter_upwards [hlin, hk_nn] with t ht hkt y w hw
        obtain ⟨v, hv, rfl⟩ := hw
        have h1 : ‖e v‖ ≤ M * ‖v‖ :=
          (e.toContinuousLinearMap.le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
        have h2 : ‖e.symm y‖ ≤ N * ‖y‖ :=
          (e.symm.toContinuousLinearMap.le_opNorm y).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y))
        have h3 : 1 + ‖e.symm y‖ ≤ N * (1 + ‖y‖) := by
          have : 1 ≤ N := le_max_right _ _; nlinarith [norm_nonneg y]
        calc ‖e v‖ ≤ M * ‖v‖ := h1
          _ ≤ M * (k t * (1 + ‖e.symm y‖)) :=
              mul_le_mul_of_nonneg_left (ht _ _ hv) (by positivity)
          _ ≤ M * (k t * (N * (1 + ‖y‖))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hkt) (by positivity)
          _ = k' t * (1 + ‖y‖) := by dsimp only [k']; ring
      ae_weak_usc_support := by
        filter_upwards [hUHC, hlin, hk_nn] with t hU_t hlin_t hkt y u p hu_weak
        have hu_norm : Tendsto u atTop (𝓝 y) :=
          (tendsto_toWeakSpace_iff_of_finiteDimensional).mp hu_weak
        have hU_t' : UpperHemicontinuous (F' t) := by
          rw [upperHemicontinuous_iff] at hU_t ⊢
          intro z U hU
          have h1 : e ⁻¹' U ∈ 𝓝ˢ (F t (e.symm z)) := by
            obtain ⟨V, hV_open, hFV, hVU⟩ := mem_nhdsSet_iff_exists.mp hU
            have h1_open : IsOpen (e ⁻¹' V) := hV_open.preimage e.continuous
            have h1_sub : F t (e.symm z) ⊆ e ⁻¹' V := fun v hv ↦ hFV ⟨v, hv, rfl⟩
            exact mem_of_superset (h1_open.mem_nhdsSet.mpr h1_sub) fun v hv ↦ hVU hv
          exact (e.symm.continuous.continuousAt.eventually (hU_t (e.symm z) (e ⁻¹' U) h1)).mono
            fun w hw ↦ by
              obtain ⟨V, hV_open, hFV, hVU⟩ := mem_nhdsSet_iff_exists.mp hw
              exact mem_of_superset
                ((e.toHomeomorph.isOpenMap V hV_open).mem_nhdsSet.mpr
                  (by rintro _ ⟨v, hv, rfl⟩; exact ⟨v, hFV hv, rfl⟩))
                (by rintro _ ⟨v, hv, rfl⟩; exact hVU hv)
        have h_lo : ∃ c : ℝ, ∀ᶠ n in atTop, c ≤ supportFun (F' t (u n)) p := by
          obtain ⟨R, hR⟩ := (isBounded_range_of_tendsto_toWeakSpace hu_weak).subset_closedBall 0
          refine ⟨-(‖p‖ * (k' t * (1 + max R 0))), Eventually.of_forall fun n ↦ ?_⟩
          have hun : ‖u n‖ ≤ max R 0 := by
            have := mem_closedBall.mp (hR (mem_range_self n)); rw [dist_zero_right] at this
            exact this.trans (le_max_left _ _)
          have hbd_n : ∀ w ∈ F' t (u n), ‖w‖ ≤ k' t * (1 + max R 0) := by
            rintro _ ⟨v, hv, rfl⟩
            have h1 : ‖e v‖ ≤ M * ‖v‖ := (e.toContinuousLinearMap.le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg v))
            have h2 : ‖e.symm (u n)‖ ≤ N * ‖u n‖ :=
              (e.symm.toContinuousLinearMap.le_opNorm (u n)).trans
                (mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg (u n)))
            have h3 : 1 + ‖e.symm (u n)‖ ≤ N * (1 + max R 0) := by
              have : 1 ≤ N := le_max_right _ _; nlinarith [le_max_right R 0]
            calc ‖e v‖ ≤ M * (k t * (1 + ‖e.symm (u n)‖)) :=
                  h1.trans (mul_le_mul_of_nonneg_left (hlin_t _ _ hv) (by positivity))
              _ ≤ M * (k t * (N * (1 + max R 0))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hkt) (by positivity)
              _ = k' t * (1 + max R 0) := by dsimp only [k']; ring
          exact (abs_le.mp (abs_supportFun_le_of_norm_le ((hne t _).image e) hbd_n)).1
        exact limsup_supportFun_le_of_upperHemicontinuous hU_t'
          (fun z ↦ (hcomp t (e.symm z)).image e.continuous)
          (fun z ↦ (hne t (e.symm z)).image e) hu_norm p h_lo }
  obtain ⟨η, hηa, hη_ac, _, hη_der⟩ := exists_hilbert_measurable_inclusion_solution hF'_cara (e x₀)
  refine ⟨fun t ↦ e.symm (η t), by simp [hηa],
    (e.symm.toContinuousLinearMap.lipschitzWith).comp_absolutelyContinuousOnInterval hη_ac, ?_⟩
  filter_upwards [hη_der] with t ⟨w, hd, hw⟩
  obtain ⟨v, hv, rfl⟩ := hw
  exact ⟨v, by simpa [Function.comp_def] using e.symm.hasFDerivAt.comp_hasDerivAt t hd,
    by simpa using hv⟩

end FiniteDimMeasurableInclusion

end ODE
