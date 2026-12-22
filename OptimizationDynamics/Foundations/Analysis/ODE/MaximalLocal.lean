/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.WellPosed
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Maximal local ODE and Carathéodory flows on open Banach domains

Constructs maximal local solutions `(tMin, tMax)` on arbitrary open domains `Ω ⊆ ℝ × E` of real
Banach spaces for locally spatially Lipschitz continuous fields and local Carathéodory fields:
1. Local Picard–Lindelöf existence via radial ball retraction and mean-value trapping.
2. Interval uniqueness, gluing, and maximal solution `(tMin, tMax)` (`maximal_local_ode_existence`).
3. Compact-escape alternative (`maximalSol_escapes_compact`) and finite-time Banach blow-up
   dichotomy (`maximalSol_norm_tendsto_atTop_of_bdd`).
4. Autonomous open-domain local semiflow law (`localFlow_semigroup_law`).
5. Local Carathéodory existence on open sets and maximal forward continuation
   (`caratheodory_local_existence_on_open`, `caratheodory_maximal_forward_extension`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace ODE

section RetractBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial retraction onto `closedBall x₁ r` in any real normed space. -/
def retractBall (x₁ : E) (r : ℝ) (y : E) : E :=
  if ‖y - x₁‖ ≤ r then y else x₁ + (r / ‖y - x₁‖) • (y - x₁)

lemma retractBall_of_mem {x₁ y : E} {r : ℝ} (hy : y ∈ closedBall x₁ r) :
    retractBall x₁ r y = y := by
  rw [mem_closedBall, dist_eq_norm] at hy
  simp [retractBall, hy]

lemma retractBall_mem_closedBall {x₁ y : E} {r : ℝ} (hr : 0 ≤ r) :
    retractBall x₁ r y ∈ closedBall x₁ r := by
  rw [mem_closedBall, dist_eq_norm]
  dsimp only [retractBall]
  split_ifs with h
  · exact h
  · have hpos : 0 < ‖y - x₁‖ := lt_of_le_of_lt hr (not_le.mp h)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr hpos.le),
      div_mul_cancel₀ _ hpos.ne']

private lemma norm_retractBall_sub_le_aux {x₁ y z : E} {r : ℝ} (hr : 0 ≤ r)
    (hy : ‖y - x₁‖ ≤ r) (hz : r < ‖z - x₁‖) :
    ‖retractBall x₁ r y - retractBall x₁ r z‖ ≤ 2 * ‖y - z‖ := by
  have hz_pos : 0 < ‖z - x₁‖ := lt_of_le_of_lt hr hz
  have h1 : retractBall x₁ r y = y := by simp [retractBall, hy]
  have h2 : retractBall x₁ r z = x₁ + (r / ‖z - x₁‖) • (z - x₁) := by
    simp [retractBall, not_le.mpr hz]
  rw [h1, h2]
  set v := y - x₁
  set w := z - x₁
  have hvw : y - (x₁ + (r / ‖w‖) • w) = (r / ‖w‖) • (v - w) + (1 - r / ‖w‖) • v := by
    dsimp only [v, w]
    rw [smul_sub, sub_smul, one_smul]
    module
  have h_le1 : r / ‖w‖ ≤ 1 := (div_le_one hz_pos).mpr hz.le
  have h_nonneg : 0 ≤ 1 - r / ‖w‖ := sub_nonneg.mpr h_le1
  have h_diff : ‖w‖ - r ≤ ‖v - w‖ := by
    have := norm_sub_norm_le w v; rw [norm_sub_rev w v] at this; linarith
  have h_t2 : (1 - r / ‖w‖) * ‖v‖ ≤ ‖v - w‖ := by
    have h_eq : (1 - r / ‖w‖) * r = (r / ‖w‖) * (‖w‖ - r) := by field_simp [hz_pos.ne']
    calc (1 - r / ‖w‖) * ‖v‖ ≤ (1 - r / ‖w‖) * r := mul_le_mul_of_nonneg_left hy h_nonneg
      _ = (r / ‖w‖) * (‖w‖ - r) := h_eq
      _ ≤ 1 * ‖v - w‖ := mul_le_mul h_le1 h_diff (sub_nonneg.mpr hz.le) zero_le_one
      _ = ‖v - w‖ := one_mul _
  rw [hvw]
  calc ‖(r / ‖w‖) • (v - w) + (1 - r / ‖w‖) • v‖
      ≤ ‖(r / ‖w‖) • (v - w)‖ + ‖(1 - r / ‖w‖) • v‖ := norm_add_le _ _
    _ = (r / ‖w‖) * ‖v - w‖ + (1 - r / ‖w‖) * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hr hz_pos.le),
          Real.norm_of_nonneg h_nonneg]
    _ ≤ 1 * ‖v - w‖ + ‖v - w‖ :=
        add_le_add (mul_le_mul_of_nonneg_right h_le1 (norm_nonneg _)) h_t2
    _ = 2 * ‖y - z‖ := by
        have hvweq : v - w = y - z := by dsimp [v, w]; abel
        rw [hvweq, one_mul]; ring

lemma lipschitzWith_retractBall (x₁ : E) {r : ℝ} (hr : 0 ≤ r) :
    LipschitzWith 2 (retractBall x₁ r) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  by_cases hy : ‖y - x₁‖ ≤ r <;> by_cases hz : ‖z - x₁‖ ≤ r
  · simp only [retractBall, hy, hz, ↓reduceIte]
    linarith [norm_nonneg (y - z)]
  · exact norm_retractBall_sub_le_aux hr hy (not_le.mp hz)
  · rw [norm_sub_rev (retractBall x₁ r y) (retractBall x₁ r z), norm_sub_rev y z]
    exact norm_retractBall_sub_le_aux hr hz (not_le.mp hy)
  · have hy_gt : r < ‖y - x₁‖ := not_le.mp hy
    have hz_gt : r < ‖z - x₁‖ := not_le.mp hz
    have hy_pos : 0 < ‖y - x₁‖ := lt_of_le_of_lt hr hy_gt
    have hz_pos : 0 < ‖z - x₁‖ := lt_of_le_of_lt hr hz_gt
    simp only [retractBall, hy, hz, ↓reduceIte]
    set v := y - x₁
    set w := z - x₁
    have hsplit : (x₁ + (r / ‖v‖) • v) - (x₁ + (r / ‖w‖) • w) =
        (r / ‖v‖) • (v - w) + (r / ‖v‖ - r / ‖w‖) • w := by
      dsimp only [v, w]
      rw [smul_sub, sub_smul]
      module
    have hr1 : r / ‖v‖ ≤ 1 := (div_le_one hy_pos).mpr hy_gt.le
    have h_eq : (r / ‖v‖ - r / ‖w‖) * ‖w‖ = r / ‖v‖ * (‖w‖ - ‖v‖) := by
      field_simp [hy_pos.ne', hz_pos.ne']
    have habs : |r / ‖v‖ - r / ‖w‖| * ‖w‖ = r / ‖v‖ * |‖w‖ - ‖v‖| := by
      calc |r / ‖v‖ - r / ‖w‖| * ‖w‖ = |r / ‖v‖ - r / ‖w‖| * |‖w‖| := by
            rw [abs_of_nonneg (norm_nonneg w)]
        _ = |(r / ‖v‖ - r / ‖w‖) * ‖w‖| := (abs_mul _ _).symm
        _ = |r / ‖v‖ * (‖w‖ - ‖v‖)| := by rw [h_eq]
        _ = r / ‖v‖ * |‖w‖ - ‖v‖| := by rw [abs_mul, abs_of_nonneg (div_nonneg hr hy_pos.le)]
    have h2 : |r / ‖v‖ - r / ‖w‖| * ‖w‖ ≤ ‖v - w‖ := habs.symm ▸
      (mul_le_mul hr1 (abs_norm_sub_norm_le w v) (abs_nonneg _) zero_le_one).trans_eq
        (by rw [one_mul, norm_sub_rev])
    rw [hsplit]
    calc ‖(r / ‖v‖) • (v - w) + (r / ‖v‖ - r / ‖w‖) • w‖
        ≤ ‖(r / ‖v‖) • (v - w)‖ + ‖(r / ‖v‖ - r / ‖w‖) • w‖ := norm_add_le _ _
      _ = (r / ‖v‖) * ‖v - w‖ + |r / ‖v‖ - r / ‖w‖| * ‖w‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hr hy_pos.le), Real.norm_eq_abs]
      _ ≤ 1 * ‖v - w‖ + ‖v - w‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hr1 (norm_nonneg _)) h2
      _ = 2 * ‖y - z‖ := by
          have hvweq : v - w = y - z := by dsimp [v, w]; abel
          rw [hvweq, one_mul]; ring

end RetractBall

section LocalODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A time-dependent vector field `f : ℝ → E → E` satisfies local Picard–Lindelöf regularity
on an open domain `Ω ⊆ ℝ × E` if every point `(t, x) ∈ Ω` admits a closed cylinder
`[t - δ, t + δ] × closedBall x r ⊆ Ω` on which `f` is uniformly spatially Lipschitz and
sectionwise continuous in time. -/
structure LocalODEField (Ω : Set (ℝ × E)) (f : ℝ → E → E) : Prop where
  isOpen : IsOpen Ω
  exists_local_lipschitz : ∀ ⦃t : ℝ⦄ ⦃x : E⦄, (t, x) ∈ Ω →
    ∃ δ > 0, ∃ r > 0, ∃ K : ℝ≥0,
      Icc (t - δ) (t + δ) ×ˢ closedBall x r ⊆ Ω ∧
      (∀ s ∈ Icc (t - δ) (t + δ), LipschitzOnWith K (f s) (closedBall x r)) ∧
      (∀ y ∈ closedBall x r, ContinuousOn (fun s ↦ f s y) (Icc (t - δ) (t + δ)))

omit [NormedSpace ℝ E] in
/-- Every locally Lipschitz autonomous vector field on an open set `U ⊆ E` yields a
`LocalODEField` on `univ ×ˢ U`. -/
lemma LocalODEField.of_autonomous_locallyLipschitz {U : Set E} {a : E → E}
    (hU : IsOpen U)
    (hLip : ∀ x ∈ U, ∃ r > 0, ∃ K : ℝ≥0,
      closedBall x r ⊆ U ∧ LipschitzOnWith K a (closedBall x r)) :
    LocalODEField (univ ×ˢ U) (fun _ x ↦ a x) where
  isOpen := isOpen_univ.prod hU
  exists_local_lipschitz _ x hx := by
    obtain ⟨r, hr, K, hsub, hK⟩ := hLip x hx.2
    refine ⟨1, zero_lt_one, r, hr, K, ?_, fun _ _ ↦ hK, fun _ _ ↦ continuousOn_const⟩
    rintro ⟨s, y⟩ ⟨_, hy⟩
    exact ⟨mem_univ s, hsub hy⟩

/-- Solution of the local ODE `(t, γ t) ∈ Ω`, `γ'(t) = f t (γ t)` on the open interval
`Ioo a b` with initial condition `γ t₀ = x₀`. -/
def IsLocalODESol (Ω : Set (ℝ × E)) (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E)
    (a b : ℝ) (γ : ℝ → E) : Prop :=
  a < t₀ ∧ t₀ < b ∧ γ t₀ = x₀ ∧ ∀ t ∈ Ioo a b, (t, γ t) ∈ Ω ∧ HasDerivAt γ (f t (γ t)) t

lemma IsLocalODESol.continuousOn {Ω : Set (ℝ × E)} {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E}
    {a b : ℝ} {γ : ℝ → E} (hγ : IsLocalODESol Ω f t₀ x₀ a b γ) :
    ContinuousOn γ (Ioo a b) :=
  fun t ht ↦ (hγ.2.2.2 t ht).2.continuousAt.continuousWithinAt

lemma isLocalODESol_neg {Ω : Set (ℝ × E)} {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E}
    {a b : ℝ} {γ : ℝ → E} (hγ : IsLocalODESol Ω f t₀ x₀ a b γ) :
    IsLocalODESol (Prod.map Neg.neg id ⁻¹' Ω) (fun t x ↦ -f (-t) x) (-t₀) x₀ (-b) (-a)
      (fun t ↦ γ (-t)) := by
  refine ⟨neg_lt_neg hγ.2.1, neg_lt_neg hγ.1, ?_, fun t ht ↦ ?_⟩
  · simp [hγ.2.2.1]
  · have hnt : -t ∈ Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hmem := (hγ.2.2.2 (-t) hnt).1
    have hder := (hγ.2.2.2 (-t) hnt).2
    refine ⟨by simpa [Prod.map] using hmem, ?_⟩
    simpa [Function.comp_def, neg_smul, one_smul] using hder.scomp t (hasDerivAt_neg t)

private lemma eqOn_Ico_of_isLocalODESol {Ω : Set (ℝ × E)} {f : ℝ → E → E}
    (hf : LocalODEField Ω f) {t₀ : ℝ} {x₀ : E} {a₁ b₁ a₂ b₂ : ℝ} {γ₁ γ₂ : ℝ → E}
    (hγ₁ : IsLocalODESol Ω f t₀ x₀ a₁ b₁ γ₁) (hγ₂ : IsLocalODESol Ω f t₀ x₀ a₂ b₂ γ₂) :
    EqOn γ₁ γ₂ (Ico t₀ (min b₁ b₂)) := by
  by_contra hnot
  set S : Set ℝ := {t ∈ Ico t₀ (min b₁ b₂) | γ₁ t ≠ γ₂ t}
  have hS_ne : S.Nonempty := by
    obtain ⟨t, ht, hne⟩ := Set.not_subset.mp hnot
    exact ⟨t, ht, hne⟩
  have hS_bdd : BddBelow S := ⟨t₀, fun _ h ↦ h.1.1⟩
  set s := sInf S
  have hs_ge : t₀ ≤ s := le_csInf hS_ne fun _ h ↦ h.1.1
  obtain ⟨t_w, ht_w, _⟩ := hS_ne
  have hs_lt : s < min b₁ b₂ := (csInf_le hS_bdd ⟨ht_w, ‹_›⟩).trans_lt ht_w.2
  have hs_eq : γ₁ s = γ₂ s := by
    by_cases hst₀ : s = t₀
    · rw [hst₀, hγ₁.2.2.1, hγ₂.2.2.1]
    · have hst₀_lt : t₀ < s := lt_of_le_of_ne hs_ge (Ne.symm hst₀)
      have h_agree : ∀ u ∈ Ico t₀ s, γ₁ u = γ₂ u := fun u hu ↦ by
        by_contra hne
        exact (not_lt.mpr (csInf_le hS_bdd ⟨⟨hu.1, hu.2.trans hs_lt⟩, hne⟩)) hu.2
      have h1_lim : Tendsto γ₁ (𝓝[<] s) (𝓝 (γ₁ s)) :=
        (hγ₁.2.2.2 s ⟨hγ₁.1.trans_le hs_ge,
          hs_lt.trans_le (min_le_left _ _)⟩).2.continuousAt.mono_left nhdsWithin_le_nhds
      have h2_lim : Tendsto γ₂ (𝓝[<] s) (𝓝 (γ₂ s)) :=
        (hγ₂.2.2.2 s ⟨hγ₂.1.trans_le hs_ge,
          hs_lt.trans_le (min_le_right _ _)⟩).2.continuousAt.mono_left nhdsWithin_le_nhds
      have h_ev : ∀ᶠ u in 𝓝[<] s, γ₁ u = γ₂ u :=
        Filter.Eventually.mono (Ico_mem_nhdsLT hst₀_lt) h_agree
      exact tendsto_nhds_unique (h1_lim.congr' h_ev) h2_lim
  have hs_mem₁ : s ∈ Ioo a₁ b₁ := ⟨hγ₁.1.trans_le hs_ge, hs_lt.trans_le (min_le_left _ _)⟩
  have hs_mem₂ : s ∈ Ioo a₂ b₂ := ⟨hγ₂.1.trans_le hs_ge, hs_lt.trans_le (min_le_right _ _)⟩
  obtain ⟨δ, hδ, r, hr, K, hsub, hLip, _⟩ :=
    hf.exists_local_lipschitz (hγ₁.2.2.2 s hs_mem₁).1
  have h1_c := (hγ₁.2.2.2 s hs_mem₁).2.continuousAt
  have h2_c := (hγ₂.2.2.2 s hs_mem₂).2.continuousAt
  obtain ⟨ε₁, hε₁, hε₁_spec⟩ := Metric.continuousAt_iff.mp h1_c r hr
  obtain ⟨ε₂, hε₂, hε₂_spec⟩ := Metric.continuousAt_iff.mp h2_c r hr
  let η : ℝ := min δ (min ((min b₁ b₂ - s) / 2) (min (ε₁ / 2) (ε₂ / 2)))
  have hη : 0 < η := by positivity
  have hη_le : η ≤ (min b₁ b₂ - s) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_δ : η ≤ δ := min_le_left _ _
  have hIcc_Ioo₁ : Icc s (s + η) ⊆ Ioo a₁ b₁ := fun u hu ↦ by
    have ⟨hus, huη⟩ := hu
    exact ⟨hγ₁.1.trans_le (hs_ge.trans hus),
      huη.trans_lt (by linarith [min_le_left b₁ b₂, hη_le, hs_lt])⟩
  have hIcc_Ioo₂ : Icc s (s + η) ⊆ Ioo a₂ b₂ := fun u hu ↦ by
    have ⟨hus, huη⟩ := hu
    exact ⟨hγ₂.1.trans_le (hs_ge.trans hus),
      huη.trans_lt (by linarith [min_le_right b₁ b₂, hη_le, hs_lt])⟩
  have hIcc_δ : Icc s (s + η) ⊆ Icc (s - δ) (s + δ) := fun u hu ↦ by
    have ⟨hus, huη⟩ := hu
    exact ⟨by linarith, by linarith⟩
  have h_gron := dist_le_of_trajectories_ODE_of_mem (δ := 0)
    (s := fun _ ↦ closedBall (γ₁ s) r)
    (fun t ht ↦ hLip t (hIcc_δ (Ico_subset_Icc_self ht)))
    ((hγ₁.continuousOn).mono hIcc_Ioo₁)
    (fun t ht ↦ (hγ₁.2.2.2 t (hIcc_Ioo₁ (Ico_subset_Icc_self ht))).2.hasDerivWithinAt)
    (fun t ht ↦ by
      rw [mem_closedBall]
      have hdt : dist t s < ε₁ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have h1 : η ≤ ε₁ / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith [ht.2]
      exact (hε₁_spec hdt).le)
    ((hγ₂.continuousOn).mono hIcc_Ioo₂)
    (fun t ht ↦ (hγ₂.2.2.2 t (hIcc_Ioo₂ (Ico_subset_Icc_self ht))).2.hasDerivWithinAt)
    (fun t ht ↦ by
      rw [mem_closedBall, hs_eq]
      have hdt : dist t s < ε₂ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have h1 : η ≤ ε₂ / 2 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        linarith [ht.2]
      exact (hε₂_spec hdt).le)
    (by simp [hs_eq])
  have h_agree_η : ∀ t ∈ Icc s (s + η), γ₁ t = γ₂ t := fun t ht ↦ by
    have hle := h_gron t ht
    rw [zero_mul] at hle
    exact dist_le_zero.mp hle
  have h_lb : s + η ≤ s := le_csInf ⟨t_w, ht_w, ‹_›⟩ fun t ht ↦ by
    by_contra hlt
    push Not at hlt
    by_cases hts : t < s
    · exact (not_lt.mpr (csInf_le hS_bdd ht)) hts
    · exact ht.2 (h_agree_η t ⟨not_lt.mp hts, hlt.le⟩)
  linarith

/-- **Local ODE uniqueness on overlapping open intervals.** Any two solutions of a
`LocalODEField` sharing an initial condition agree on the intersection of their intervals. -/
theorem eqOn_of_isLocalODESol {Ω : Set (ℝ × E)} {f : ℝ → E → E} (hf : LocalODEField Ω f)
    {t₀ : ℝ} {x₀ : E} {a₁ b₁ a₂ b₂ : ℝ} {γ₁ γ₂ : ℝ → E}
    (hγ₁ : IsLocalODESol Ω f t₀ x₀ a₁ b₁ γ₁) (hγ₂ : IsLocalODESol Ω f t₀ x₀ a₂ b₂ γ₂) :
    EqOn γ₁ γ₂ (Ioo (max a₁ a₂) (min b₁ b₂)) := by
  intro t ht
  by_cases hge : t₀ ≤ t
  · exact eqOn_Ico_of_isLocalODESol hf hγ₁ hγ₂ ⟨hge, ht.2⟩
  · have hf_neg : LocalODEField (Prod.map Neg.neg id ⁻¹' Ω) (fun s x ↦ -f (-s) x) := by
      refine ⟨hf.isOpen.preimage (continuous_neg.prodMap continuous_id), fun s x hs ↦ ?_⟩
      obtain ⟨δ, hδ, r, hr, K, hsub, hLip, hcont⟩ :=
        hf.exists_local_lipschitz (by simpa [Prod.map] using hs)
      refine ⟨δ, hδ, r, hr, K, ?_, fun u hu ↦ ?_, fun y hy ↦ ?_⟩
      · rintro ⟨u, y⟩ ⟨hu, hy⟩
        have hnu : -u ∈ Icc (-s - δ) (-s + δ) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
        exact hsub ⟨hnu, hy⟩
      · have hnu : -u ∈ Icc (-s - δ) (-s + δ) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
        exact (hLip (-u) hnu).neg
      · have hcont' := (hcont y hy).comp continuous_neg.continuousOn fun u hu ↦ by
          have ⟨hu1, hu2⟩ := (hu : u ∈ Icc (s - δ) (s + δ))
          exact (⟨by linarith, by linarith⟩ : -u ∈ Icc (-s - δ) (-s + δ))
        exact fun u hu ↦ (hcont' u hu).neg
    have hnt_mem : -t ∈ Ioo (max (-b₁) (-b₂)) (min (-a₁) (-a₂)) :=
      ⟨max_lt (by linarith [ht.2, min_le_left b₁ b₂]) (by linarith [ht.2, min_le_right b₁ b₂]),
        lt_min (by linarith [ht.1, le_max_left a₁ a₂]) (by linarith [ht.1, le_max_right a₁ a₂])⟩
    have heq := eqOn_Ico_of_isLocalODESol hf_neg (isLocalODESol_neg hγ₁) (isLocalODESol_neg hγ₂)
      ⟨by linarith, hnt_mem.2⟩
    simpa using heq

section Complete

variable [CompleteSpace E]

private lemma localODE_retract_sol {Ω : Set (ℝ × E)} {f : ℝ → E → E}
    {T δ r C : ℝ} {xStar : E} {K : ℝ≥0} (hδ : 0 < δ) (hr : 0 < r)
    (hsub : Icc (T - δ) (T + δ) ×ˢ closedBall xStar r ⊆ Ω)
    (hLip : ∀ s ∈ Icc (T - δ) (T + δ), LipschitzOnWith K (f s) (closedBall xStar r))
    (hcont : ∀ y ∈ closedBall xStar r, ContinuousOn (fun s ↦ f s y) (Icc (T - δ) (T + δ)))
    (hC : ∀ s ∈ Icc (T - δ) (T + δ), ‖f s xStar‖ ≤ C) :
    ∃ δ₁ > 0, δ₁ ≤ δ / 2 ∧ ∀ {t₁ : ℝ} {x₁ : E},
      |t₁ - T| ≤ δ₁ / 2 → dist x₁ xStar ≤ r / 2 →
      ∃ γ : ℝ → E, IsLocalODESol Ω f t₁ x₁ (t₁ - δ₁) (t₁ + δ₁) γ := by
  let M : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  let a : ℝ≥0 := ⟨r / 2, by positivity⟩
  let L : ℝ≥0 := M + K * ⟨r, hr.le⟩
  let δ₁ : ℝ := min (δ / 2) ((r / 2) / (2 * ((L : ℝ) + 1)))
  have hδ₁ : 0 < δ₁ := by positivity
  refine ⟨δ₁, hδ₁, min_le_left _ _, fun {t₁} {x₁} ht₁ hx₁ ↦ ?_⟩
  have h_ic : Icc (t₁ - δ₁) (t₁ + δ₁) ⊆ Icc (T - δ) (T + δ) := fun s hs ↦ by
    have hδ₁_le : δ₁ ≤ δ / 2 := min_le_left _ _
    have ht_b := abs_le.mp ht₁
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h_ball_sub : closedBall x₁ (r / 2) ⊆ closedBall xStar r := fun y hy ↦
    (dist_triangle y x₁ xStar).trans (add_le_add hy hx₁ |>.trans (by linarith))
  let ftilde : ℝ → E → E := fun s y ↦ f s (retractBall x₁ (r / 2) y)
  have hret := lipschitzWith_retractBall x₁ (by positivity : 0 ≤ r / 2)
  have ht₁_mem : t₁ ∈ Icc (t₁ - δ₁) (t₁ + δ₁) := ⟨by linarith, by linarith⟩
  have h_norm_ftilde : ∀ s ∈ Icc (t₁ - δ₁) (t₁ + δ₁), ∀ z, ‖ftilde s z‖ ≤ (L : ℝ) := by
    intro s hs z
    have hs' : s ∈ Icc (T - δ) (T + δ) := h_ic hs
    have hf0 : ‖f s xStar‖ ≤ (M : ℝ) := (hC s hs').trans (le_max_left C 0)
    have hy_mem : retractBall x₁ (r / 2) z ∈ closedBall xStar r :=
      h_ball_sub (retractBall_mem_closedBall (by positivity))
    have hlip : ‖f s (retractBall x₁ (r / 2) z) - f s xStar‖ ≤ (K : ℝ) * r := by
      rw [← dist_eq_norm]
      refine ((hLip s hs').dist_le_mul (retractBall x₁ (r / 2) z) hy_mem xStar
        (mem_closedBall_self hr.le)).trans ?_
      exact mul_le_mul_of_nonneg_left (mem_closedBall.mp hy_mem) K.coe_nonneg
    have htri : ‖ftilde s z‖ ≤ ‖f s xStar‖ + ‖f s (retractBall x₁ (r / 2) z) - f s xStar‖ := by
      simpa [ftilde] using norm_add_le (f s xStar) (f s (retractBall x₁ (r / 2) z) - f s xStar)
    change ‖ftilde s z‖ ≤ (M : ℝ) + (K : ℝ) * r
    linarith
  have hPL : IsPicardLindelof ftilde (⟨t₁, ht₁_mem⟩ : Icc (t₁ - δ₁) (t₁ + δ₁)) x₁ a 0 L
      (2 * K) := by
    refine
      { lipschitzOnWith := fun s hs ↦ ?_
        continuousOn := fun y _ ↦
          (hcont (retractBall x₁ (r / 2) y)
            (h_ball_sub (retractBall_mem_closedBall (by positivity)))).mono h_ic
        norm_le := fun s hs z _ ↦ h_norm_ftilde s hs z
        mul_max_le := ?_ }
    · have hs' : s ∈ Icc (T - δ) (T + δ) := h_ic hs
      have h_comp : LipschitzOnWith (K * 2) (ftilde s) univ :=
        ((hLip s hs').mono h_ball_sub).comp (hret.lipschitzOnWith (s := univ))
          (fun _ _ ↦ retractBall_mem_closedBall (by positivity))
      exact (mul_comm K 2 ▸ h_comp).mono (subset_univ _)
    · have hmax : max (t₁ + δ₁ - t₁) (t₁ - (t₁ - δ₁)) = δ₁ := by simp
      have h1 : δ₁ ≤ (r / 2) / (2 * ((L : ℝ) + 1)) := min_le_right _ _
      have hpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      have h2 : (L : ℝ) * ((r / 2) / (2 * ((L : ℝ) + 1))) ≤ r / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        nlinarith [L.coe_nonneg, hr]
      have h3 : (L : ℝ) * δ₁ ≤ (a : ℝ) :=
        ((mul_le_mul_of_nonneg_left h1 L.coe_nonneg).trans h2).trans
          (by change r / 4 ≤ r / 2; linarith)
      change (L : ℝ) * max (t₁ + δ₁ - t₁) (t₁ - (t₁ - δ₁)) ≤ (a : ℝ) - 0
      rw [hmax]
      linarith
  obtain ⟨γ, hγ₀, hγ_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hγ_ball : ∀ s ∈ Icc (t₁ - δ₁) (t₁ + δ₁), γ s ∈ closedBall x₁ (r / 2) := by
    intro s hs
    rw [mem_closedBall, dist_eq_norm, ← hγ₀]
    have hmvi := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := γ) (f' := fun t ↦ ftilde t (γ t)) (s := Icc (t₁ - δ₁) (t₁ + δ₁)) (C := (L : ℝ))
      hγ_deriv (fun t ht ↦ h_norm_ftilde t ht (γ t)) (convex_Icc _ _) ht₁_mem hs
    have hdt : ‖s - t₁‖ ≤ δ₁ := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 : δ₁ ≤ (r / 2) / (2 * ((L : ℝ) + 1)) := min_le_right _ _
    have h2 : (L : ℝ) * ((r / 2) / (2 * ((L : ℝ) + 1))) ≤ r / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      nlinarith [L.coe_nonneg, hr]
    exact hmvi.trans ((mul_le_mul_of_nonneg_left (hdt.trans h1) L.coe_nonneg).trans
      (h2.trans (by linarith)))
  refine ⟨γ, ⟨by linarith, by linarith, hγ₀, fun t ht ↦ ?_⟩⟩
  have ht_cc : t ∈ Icc (t₁ - δ₁) (t₁ + δ₁) := Ioo_subset_Icc_self ht
  refine ⟨hsub ⟨h_ic ht_cc, h_ball_sub (hγ_ball t ht_cc)⟩, ?_⟩
  have h_eq := (hγ_deriv t ht_cc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  rwa [show ftilde t (γ t) = f t (γ t) by
    simp [ftilde, retractBall_of_mem (hγ_ball t ht_cc)]] at h_eq

/-- Local Picard–Lindelöf existence on an open domain `Ω ⊆ ℝ × E` via radial ball retraction
and mean-value trapping. -/
theorem LocalODEField.exists_isLocalODESol {Ω : Set (ℝ × E)} {f : ℝ → E → E}
    (hf : LocalODEField Ω f) {t₀ : ℝ} {x₀ : E} (hmem : (t₀, x₀) ∈ Ω) :
    ∃ δ > 0, ∃ γ : ℝ → E,
      IsLocalODESol Ω f (t₀ := t₀) (x₀ := x₀) (t₀ - δ) (t₀ + δ) γ := by
  obtain ⟨δ, hδ, r, hr, K, hsub, hLip, hcont⟩ := hf.exists_local_lipschitz hmem
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont x₀ (mem_closedBall_self hr.le))
  obtain ⟨δ₁, hδ₁, _, hstep⟩ := localODE_retract_sol hδ hr hsub hLip hcont hC
  exact ⟨δ₁, hδ₁, hstep (by simp only [sub_self, abs_zero]; positivity)
    (by simp only [dist_self]; positivity)⟩

omit [CompleteSpace E] in
private lemma glue_isLocalODESol {Ω : Set (ℝ × E)} {f : ℝ → E → E} (hf : LocalODEField Ω f)
    {t₀ : ℝ} {x₀ : E} {a₁ b₁ a₂ b₂ : ℝ} {γ₁ γ₂ : ℝ → E}
    (hγ₁ : IsLocalODESol Ω f t₀ x₀ a₁ b₁ γ₁) (hγ₂ : IsLocalODESol Ω f t₀ x₀ a₂ b₂ γ₂) :
    ∃ γ : ℝ → E, IsLocalODESol Ω f t₀ x₀ (min a₁ a₂) (max b₁ b₂) γ := by
  let γL : ℝ → E := if a₁ ≤ a₂ then γ₁ else γ₂
  let γR : ℝ → E := if b₁ ≤ b₂ then γ₂ else γ₁
  have hγL : IsLocalODESol Ω f t₀ x₀ (min a₁ a₂) (min b₁ b₂) γL := by
    by_cases h : a₁ ≤ a₂
    · simp only [γL, h, ↓reduceIte, min_eq_left h]
      exact ⟨hγ₁.1, lt_min hγ₁.2.1 hγ₂.2.1, hγ₁.2.2.1,
        fun t ht ↦ hγ₁.2.2.2 t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩⟩
    · have h' : a₂ ≤ a₁ := (not_le.mp h).le
      simp only [γL, h, ↓reduceIte, min_eq_right h']
      exact ⟨hγ₂.1, lt_min hγ₁.2.1 hγ₂.2.1, hγ₂.2.2.1,
        fun t ht ↦ hγ₂.2.2.2 t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩⟩
  have hγR : IsLocalODESol Ω f t₀ x₀ (max a₁ a₂) (max b₁ b₂) γR := by
    by_cases h : b₁ ≤ b₂
    · simp only [γR, h, ↓reduceIte, max_eq_right h]
      exact ⟨max_lt hγ₁.1 hγ₂.1, hγ₂.2.1, hγ₂.2.2.1,
        fun t ht ↦ hγ₂.2.2.2 t ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩⟩
    · have h' : b₂ ≤ b₁ := (not_le.mp h).le
      simp only [γR, h, ↓reduceIte, max_eq_left h']
      exact ⟨max_lt hγ₁.1 hγ₂.1, hγ₁.2.1, hγ₁.2.2.1,
        fun t ht ↦ hγ₁.2.2.2 t ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩⟩
  let γ : ℝ → E := fun t ↦ if t ≤ t₀ then γL t else γR t
  have heq : EqOn γL γR (Ioo (max a₁ a₂) (min b₁ b₂)) := by
    have := eqOn_of_isLocalODESol hf hγL hγR
    rwa [max_eq_right (min_le_max), min_eq_left (min_le_max)] at this
  refine ⟨γ, min_lt_iff.mpr (Or.inl hγ₁.1), lt_max_iff.mpr (Or.inl hγ₁.2.1),
    by simp [γ, hγL.2.2.1], ?_⟩
  intro t ht
  rcases lt_trichotomy t t₀ with hlt | ht_eq0 | hgt
  · have htL : t ∈ Ioo (min a₁ a₂) (min b₁ b₂) := ⟨ht.1, hlt.trans (lt_min hγ₁.2.1 hγ₂.2.1)⟩
    have hspec := hγL.2.2.2 t htL
    refine ⟨by simp [γ, hlt.le, hspec.1], ?_⟩
    exact (hspec.2.congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦
        show γ s = γL s by simp [γ, hs.le])).congr_deriv (by simp [γ, hlt.le])
  · subst t
    have ht_mid : t₀ ∈ Ioo (max a₁ a₂) (min b₁ b₂) :=
      ⟨max_lt hγ₁.1 hγ₂.1, lt_min hγ₁.2.1 hγ₂.2.1⟩
    have hspec := hγL.2.2.2 t₀ ⟨min_lt_iff.mpr (Or.inl hγ₁.1), lt_min hγ₁.2.1 hγ₂.2.1⟩
    refine ⟨by simp [γ, hspec.1], ?_⟩
    refine hspec.2.congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioo_mem_nhds ht_mid.1 ht_mid.2) fun s hs ↦ ?_) |>.congr_deriv
      (by simp [γ])
    by_cases hs0 : s ≤ t₀
    · simp [γ, hs0]
    · simp [γ, hs0, heq hs]
  · have htR : t ∈ Ioo (max a₁ a₂) (max b₁ b₂) := ⟨(max_lt hγ₁.1 hγ₂.1).trans hgt, ht.2⟩
    have hspec := hγR.2.2.2 t htR
    refine ⟨by simp [γ, not_le.mpr hgt, hspec.1], ?_⟩
    exact (hspec.2.congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hgt) fun s hs ↦
        show γ s = γR s by simp [γ, not_le.mpr hs])).congr_deriv (by simp [γ, not_le.mpr hgt])

/-- Lower endpoint of the maximal interval of existence for `LocalODEField Ω f` from
`(t₀, x₀) ∈ Ω`. -/
def maximalMinTime (Ω : Set (ℝ × E)) (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) : EReal :=
  ⨅ p : {p : ℝ × ℝ // ∃ γ, IsLocalODESol Ω f t₀ x₀ p.1 p.2 γ}, (p.1.1 : EReal)

/-- Upper endpoint of the maximal interval of existence for `LocalODEField Ω f` from
`(t₀, x₀) ∈ Ω`. -/
def maximalMaxTime (Ω : Set (ℝ × E)) (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) : EReal :=
  ⨆ p : {p : ℝ × ℝ // ∃ γ, IsLocalODESol Ω f t₀ x₀ p.1 p.2 γ}, (p.1.2 : EReal)

/-- Canonical maximal local ODE trajectory on `(maximalMinTime, maximalMaxTime)`. -/
def maximalODESol (Ω : Set (ℝ × E)) (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (t : ℝ) : E := by
  classical
  exact if h : ∃ p : {p : ℝ × ℝ // ∃ γ, IsLocalODESol Ω f t₀ x₀ p.1 p.2 γ},
      t ∈ Ioo p.1.1 p.1.2
    then h.choose.2.choose t
    else x₀

omit [CompleteSpace E] in
lemma maximalODESol_eq_of_isLocalODESol {Ω : Set (ℝ × E)} {f : ℝ → E → E}
    (hf : LocalODEField Ω f) {t₀ : ℝ} {x₀ : E} {a b : ℝ} {γ : ℝ → E}
    (hγ : IsLocalODESol Ω f t₀ x₀ a b γ) {t : ℝ} (ht : t ∈ Ioo a b) :
    maximalODESol Ω f t₀ x₀ t = γ t := by
  classical
  have hex : ∃ p : {p : ℝ × ℝ // ∃ γ', IsLocalODESol Ω f t₀ x₀ p.1 p.2 γ'},
      t ∈ Ioo p.1.1 p.1.2 := ⟨⟨(a, b), γ, hγ⟩, ht⟩
  simp only [maximalODESol, hex, ↓reduceDIte]
  let p := hex.choose
  exact eqOn_of_isLocalODESol hf p.2.choose_spec hγ ⟨max_lt hex.choose_spec.1 ht.1,
    lt_min hex.choose_spec.2 ht.2⟩

omit [CompleteSpace E] in
private lemma exists_localSol_covering {Ω : Set (ℝ × E)} {f : ℝ → E → E}
    (hf : LocalODEField Ω f) {t₀ : ℝ} {x₀ : E}
    {t : ℝ} (ht_min : maximalMinTime Ω f t₀ x₀ < (t : EReal))
    (ht_max : (t : EReal) < maximalMaxTime Ω f t₀ x₀) :
    ∃ a b : ℝ, ∃ γ : ℝ → E, IsLocalODESol Ω f t₀ x₀ a b γ ∧ t ∈ Ioo a b := by
  obtain ⟨⟨⟨a₁, b₁⟩, γ₁, hγ₁⟩, h₁⟩ := iInf_lt_iff.mp ht_min
  obtain ⟨⟨⟨a₂, b₂⟩, γ₂, hγ₂⟩, h₂⟩ := lt_iSup_iff.mp ht_max
  obtain ⟨γ, hγ⟩ := glue_isLocalODESol hf hγ₁ hγ₂
  exact ⟨min a₁ a₂, max b₁ b₂, γ, hγ,
    min_lt_iff.mpr (Or.inl (EReal.coe_lt_coe_iff.mp h₁)),
    lt_max_iff.mpr (Or.inr (EReal.coe_lt_coe_iff.mp h₂))⟩

/-- **Maximal local ODE existence and uniqueness on open Banach sets** ([coddington1955]).
Given a `LocalODEField Ω f` on an open set `Ω ⊆ ℝ × E` and `(t₀, x₀) ∈ Ω`, constructs the open
maximal existence interval `(tMin, tMax)` around `t₀` and the unique maximal trajectory
`maximalODESol Ω f t₀ x₀` solving `γ'(t) = f t (γ t)` inside `Ω`. -/
@[main_result, cite coddington1955
  "Chapter 1, Theorems 1.1 & 2.1, Maximal local ODE existence on open Banach sets"]
theorem maximal_local_ode_existence {Ω : Set (ℝ × E)} {f : ℝ → E → E}
    (hf : LocalODEField Ω f) {t₀ : ℝ} {x₀ : E} (hmem : (t₀, x₀) ∈ Ω) :
    maximalMinTime Ω f t₀ x₀ < (t₀ : EReal) ∧
    (t₀ : EReal) < maximalMaxTime Ω f t₀ x₀ ∧
    maximalODESol Ω f t₀ x₀ t₀ = x₀ ∧
    (∀ t : ℝ, maximalMinTime Ω f t₀ x₀ < (t : EReal) → (t : EReal) < maximalMaxTime Ω f t₀ x₀ →
      (t, maximalODESol Ω f t₀ x₀ t) ∈ Ω ∧
      HasDerivAt (maximalODESol Ω f t₀ x₀) (f t (maximalODESol Ω f t₀ x₀ t)) t) ∧
    (∀ a b : ℝ, ∀ γ : ℝ → E, IsLocalODESol Ω f t₀ x₀ a b γ →
      maximalMinTime Ω f t₀ x₀ ≤ (a : EReal) ∧
      (b : EReal) ≤ maximalMaxTime Ω f t₀ x₀ ∧
      EqOn γ (maximalODESol Ω f t₀ x₀) (Ioo a b)) := by
  obtain ⟨δ₀, hδ₀, γ₀, hγ₀⟩ := hf.exists_isLocalODESol hmem
  let p₀ : {p : ℝ × ℝ // ∃ γ, IsLocalODESol Ω f t₀ x₀ p.1 p.2 γ} := ⟨(t₀ - δ₀, t₀ + δ₀), γ₀, hγ₀⟩
  have hmin_lt : maximalMinTime Ω f t₀ x₀ < (t₀ : EReal) :=
    (iInf_le (fun q : {p : ℝ × ℝ // ∃ γ, IsLocalODESol Ω f t₀ x₀ p.1 p.2 γ} ↦ (q.1.1 : EReal))
      p₀).trans_lt (show ((t₀ - δ₀ : ℝ) : EReal) < t₀ from EReal.coe_lt_coe_iff.mpr (by linarith))
  have hmax_gt : (t₀ : EReal) < maximalMaxTime Ω f t₀ x₀ :=
    lt_of_lt_of_le (show (t₀ : EReal) < ((t₀ + δ₀ : ℝ) : EReal) from
      EReal.coe_lt_coe_iff.mpr (by linarith))
      (le_iSup (fun q : {p : ℝ × ℝ // ∃ γ, IsLocalODESol Ω f t₀ x₀ p.1 p.2 γ} ↦ (q.1.2 : EReal))
        p₀)
  have hinit : maximalODESol Ω f t₀ x₀ t₀ = x₀ := by
    rw [maximalODESol_eq_of_isLocalODESol hf hγ₀ ⟨by linarith, by linarith⟩, hγ₀.2.2.1]
  refine ⟨hmin_lt, hmax_gt, hinit, fun t ht_min ht_max ↦ ?_, fun a b γ hγ ↦ ?_⟩
  · obtain ⟨a, b, γ, hγ, ht⟩ := exists_localSol_covering hf ht_min ht_max
    have hmem_t := (hγ.2.2.2 t ht).1
    have hder_t := (hγ.2.2.2 t ht).2
    have hmax_eq : maximalODESol Ω f t₀ x₀ t = γ t :=
      maximalODESol_eq_of_isLocalODESol hf hγ ht
    refine ⟨hmax_eq ▸ hmem_t, ?_⟩
    rw [hmax_eq]
    exact hder_t.congr_of_eventuallyEq (Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
      maximalODESol_eq_of_isLocalODESol hf hγ hs)
  · let p : {p : ℝ × ℝ // ∃ γ, IsLocalODESol Ω f t₀ x₀ p.1 p.2 γ} := ⟨(a, b), γ, hγ⟩
    exact ⟨iInf_le (fun q : {p : ℝ × ℝ // ∃ γ, IsLocalODESol Ω f t₀ x₀ p.1 p.2 γ} ↦
        (q.1.1 : EReal)) p,
      le_iSup (fun q : {p : ℝ × ℝ // ∃ γ, IsLocalODESol Ω f t₀ x₀ p.1 p.2 γ} ↦
        (q.1.2 : EReal)) p,
      fun t ht ↦ (maximalODESol_eq_of_isLocalODESol hf hγ ht).symm⟩

omit [CompleteSpace E] in
private lemma extend_localODESol_right {Ω : Set (ℝ × E)} {f : ℝ → E → E}
    (hf : LocalODEField Ω f) {t₀ t₁ : ℝ} {x₀ : E} {a₁ b₁ a₂ b₂ : ℝ} {γ₁ γ₂ : ℝ → E}
    (hγ₁ : IsLocalODESol Ω f t₀ x₀ a₁ b₁ γ₁) (hγ₂ : IsLocalODESol Ω f t₁ (γ₁ t₁) a₂ b₂ γ₂)
    (ht₁_mem : t₁ ∈ Ioo (max t₀ a₂) (min b₁ b₂)) :
    ∃ γ : ℝ → E, IsLocalODESol Ω f t₀ x₀ a₁ b₂ γ := by
  have hγ₁_at : IsLocalODESol Ω f t₁ (γ₁ t₁) a₁ b₁ γ₁ :=
    ⟨hγ₁.1.trans (lt_of_le_of_lt (le_max_left _ _) ht₁_mem.1),
      ht₁_mem.2.trans_le (min_le_left _ _), rfl, hγ₁.2.2.2⟩
  have heq := eqOn_of_isLocalODESol hf hγ₁_at hγ₂
  let γ : ℝ → E := fun t ↦ if t ≤ t₁ then γ₁ t else γ₂ t
  refine ⟨γ, hγ₁.1, (lt_of_le_of_lt (le_max_left _ _) ht₁_mem.1).trans
    (ht₁_mem.2.trans_le (min_le_right _ _)), ?_, ?_⟩
  · have ht₀_le : t₀ ≤ t₁ := (le_max_left t₀ a₂).trans ht₁_mem.1.le
    simp [γ, ht₀_le, hγ₁.2.2.1]
  · intro t ht
    rcases lt_trichotomy t t₁ with hlt | ht_eq1 | hgt
    · have ht1 : t ∈ Ioo a₁ b₁ := ⟨ht.1, hlt.trans (ht₁_mem.2.trans_le (min_le_left _ _))⟩
      refine ⟨by simp [γ, hlt.le, (hγ₁.2.2.2 t ht1).1], ?_⟩
      exact ((hγ₁.2.2.2 t ht1).2.congr_of_eventuallyEq
        (Filter.Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦
          show γ s = γ₁ s by simp [γ, hs.le])).congr_deriv (by simp [γ, hlt.le])
    · subst t
      have ht_mid : t₁ ∈ Ioo (max a₁ a₂) (min b₁ b₂) :=
        ⟨max_lt (hγ₁.1.trans (lt_of_le_of_lt (le_max_left _ _) ht₁_mem.1))
          (lt_of_le_of_lt (le_max_right _ _) ht₁_mem.1), ht₁_mem.2⟩
      have hspec := hγ₁.2.2.2 t₁ ⟨hγ₁.1.trans (lt_of_le_of_lt (le_max_left _ _) ht₁_mem.1),
        ht₁_mem.2.trans_le (min_le_left _ _)⟩
      refine ⟨by simp [γ, hspec.1], ?_⟩
      refine (hspec.2.congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioo_mem_nhds ht_mid.1 ht_mid.2) fun s hs ↦ ?_)).congr_deriv
        (by simp [γ])
      by_cases hs1 : s ≤ t₁
      · simp [γ, hs1]
      · simp [γ, hs1, heq hs]
    · have ht2 : t ∈ Ioo a₂ b₂ := ⟨(lt_of_le_of_lt (le_max_right _ _) ht₁_mem.1).trans hgt, ht.2⟩
      refine ⟨by simp [γ, not_le.mpr hgt, (hγ₂.2.2.2 t ht2).1], ?_⟩
      exact ((hγ₂.2.2.2 t ht2).2.congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioi_mem_nhds hgt) fun s hs ↦
          show γ s = γ₂ s by simp [γ, not_le.mpr hs])).congr_deriv (by simp [γ, not_le.mpr hgt])

private lemma contradict_maximalMaxTime_of_near {Ω : Set (ℝ × E)} {f : ℝ → E → E}
    (hf : LocalODEField Ω f) {t₀ T : ℝ} {x₀ xStar : E}
    (hmax : maximalMaxTime Ω f t₀ x₀ = (T : EReal)) (hxStar_Ω : (T, xStar) ∈ Ω)
    (hnear : ∀ δ₀ > 0, ∀ r₀ > 0, ∃ t₁ ∈ Ioo (max t₀ (T - δ₀)) T,
      dist (maximalODESol Ω f t₀ x₀ t₁) xStar < r₀) : False := by
  obtain ⟨δ, hδ, r, hr, K_lip, hsub, hLip, hcont⟩ := hf.exists_local_lipschitz hxStar_Ω
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont xStar (mem_closedBall_self hr.le))
  obtain ⟨δ₁, hδ₁, _, hstep⟩ := localODE_retract_sol hδ hr hsub hLip hcont hC
  obtain ⟨t₁, ht₁_mem, hk_x⟩ := hnear (δ₁ / 2) (by positivity) (r / 2) (by positivity)
  let x₁ := maximalODESol Ω f t₀ x₀ t₁
  have ht₁_lt_T : t₁ < T := ht₁_mem.2
  have ht₁_gt_t₀ : t₀ < t₁ := (le_max_left _ _).trans_lt ht₁_mem.1
  have hT_sub_t₁ : T - t₁ < δ₁ / 2 := by linarith [le_max_right t₀ (T - δ₁ / 2), ht₁_mem.1]
  have htabs : |t₁ - T| ≤ δ₁ / 2 := by
    rw [abs_of_neg (sub_neg.mpr ht₁_lt_T), neg_sub]; exact hT_sub_t₁.le
  obtain ⟨γ₂, hγ₂_sol⟩ := hstep htabs hk_x.le
  have ht₁_lt_max : (t₁ : EReal) < maximalMaxTime Ω f t₀ x₀ := by
    rw [hmax, EReal.coe_lt_coe_iff]
    exact ht₁_lt_T
  obtain ⟨⟨⟨a₀, b₀⟩, γ₀, hγ₀⟩, hb₀⟩ := lt_iSup_iff.mp ht₁_lt_max
  have ht₁_lt_b₀ : t₁ < b₀ := EReal.coe_lt_coe_iff.mp hb₀
  have hγ₀_eq : γ₀ t₁ = x₁ :=
    (maximalODESol_eq_of_isLocalODESol hf hγ₀ ⟨hγ₀.1.trans ht₁_gt_t₀, ht₁_lt_b₀⟩).symm
  have hγ₂' : IsLocalODESol Ω f t₁ (γ₀ t₁) (t₁ - δ₁) (t₁ + δ₁) γ₂ := hγ₀_eq ▸ hγ₂_sol
  obtain ⟨γ_ext, hγ_ext⟩ := extend_localODESol_right hf hγ₀ hγ₂'
    ⟨max_lt ht₁_gt_t₀ (by linarith), lt_min ht₁_lt_b₀ (by linarith)⟩
  have h_le : ((t₁ + δ₁ : ℝ) : EReal) ≤ maximalMaxTime Ω f t₀ x₀ :=
    le_iSup (fun q : {p : ℝ × ℝ // ∃ γ, IsLocalODESol Ω f t₀ x₀ p.1 p.2 γ} ↦ (q.1.2 : EReal))
      ⟨(a₀, t₁ + δ₁), γ_ext, hγ_ext⟩
  rw [hmax, EReal.coe_le_coe_iff] at h_le
  linarith

omit [CompleteSpace E] in
private lemma tendsto_subseq_from_freq {t₀ T : ℝ} {φ : ℕ → ℕ} {t : ℕ → ℝ}
    (hφ : StrictMono φ) (ht : ∀ n : ℕ, t n ∈ Ioo (max t₀ (T - (n + 1 : ℝ)⁻¹)) T) :
    Tendsto (fun k ↦ t (φ k)) atTop (𝓝 T) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk ↦ ?_⟩
  have h1 := lt_of_le_of_lt (le_max_right t₀ (T - (φ k + 1 : ℝ)⁻¹)) (ht (φ k)).1
  have hinv : (φ k + 1 : ℝ)⁻¹ ≤ 1 / (N + 1 : ℝ) := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ (hk.trans (hφ.id_le k)))
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (ht (φ k)).2), neg_sub]
  linarith

/-- **Compact-set escape alternative on open Banach domains** ([coddington1955]).
If the maximal forward existence time `maximalMaxTime Ω f t₀ x₀` is finite (`= T`), then the
maximal trajectory `(t, maximalODESol Ω f t₀ x₀ t)` eventually leaves every compact subset
`K ⊆ Ω` as `t → T⁻`. -/
@[main_result, cite coddington1955
  "Chapter 1, Theorem 2.1, Compact-set escape alternative on open domains"]
theorem maximalSol_escapes_compact {Ω : Set (ℝ × E)} {f : ℝ → E → E}
    (hf : LocalODEField Ω f) {t₀ T : ℝ} {x₀ : E} (hmem : (t₀, x₀) ∈ Ω)
    (hmax : maximalMaxTime Ω f t₀ x₀ = (T : EReal))
    {K_set : Set (ℝ × E)} (hK_comp : IsCompact K_set) (hK_sub : K_set ⊆ Ω) :
    ∀ᶠ t in 𝓝[<] T, (t, maximalODESol Ω f t₀ x₀ t) ∉ K_set := by
  have ht₀_lt : t₀ < T := by
    have := (maximal_local_ode_existence hf hmem).2.1
    rwa [hmax, EReal.coe_lt_coe_iff] at this
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∃ᶠ t in 𝓝[<] T, (t, maximalODESol Ω f t₀ x₀ t) ∈ K_set :=
    hnot.mono fun _ ht ↦ not_not.mp ht
  have hseq : ∀ n : ℕ, ∃ t ∈ Ioo (max t₀ (T - (n + 1 : ℝ)⁻¹)) T,
      (t, maximalODESol Ω f t₀ x₀ t) ∈ K_set := fun n ↦
    Filter.frequently_iff.mp hfreq (Ioo_mem_nhdsLT
      (max_lt ht₀_lt (by linarith [show (0 : ℝ) < (n + 1 : ℝ)⁻¹ by positivity])))
  choose t ht_mem ht_K using hseq
  obtain ⟨⟨T', xStar⟩, hxStar_K, φ, hφ_mono, hφ_lim⟩ := hK_comp.isSeqCompact (fun n ↦ ht_K n)
  have ht_lim : Tendsto (fun k ↦ t (φ k)) atTop (𝓝 T) :=
    tendsto_subseq_from_freq hφ_mono ht_mem
  have hT_eq : T' = T :=
    tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp hφ_lim) ht_lim
  subst T'
  have hx_lim : Tendsto (fun k ↦ maximalODESol Ω f t₀ x₀ (t (φ k))) atTop (𝓝 xStar) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  refine contradict_maximalMaxTime_of_near hf hmax (hK_sub hxStar_K) fun δ₀ hδ₀ r₀ hr₀ ↦ ?_
  obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp ht_lim δ₀ hδ₀
  obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp hx_lim r₀ hr₀
  let k := max k₁ k₂
  have hkt : T - δ₀ < t (φ k) := by
    have := hk₁ k (le_max_left _ _)
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (ht_mem (φ k)).2), neg_sub] at this
    linarith
  exact ⟨t (φ k), ⟨max_lt ((le_max_left _ _).trans_lt (ht_mem (φ k)).1) hkt, (ht_mem (φ k)).2⟩,
    hk₂ k (le_max_right _ _)⟩

/-- **Finite-time Banach blow-up dichotomy** ([coddington1955]).
If `f` is a `LocalODEField` on all of `ℝ × E` that maps bounded subsets to bounded subsets,
and `maximalMaxTime univ f t₀ x₀ = T < ∞`, then `‖maximalODESol univ f t₀ x₀ t‖ → ∞` as
`t → T⁻`. No finite-dimensionality or properness is needed. -/
@[main_result, cite coddington1955
  "Chapter 1, Theorem 2.1, Finite-time Banach blow-up dichotomy"]
theorem maximalSol_norm_tendsto_atTop_of_bdd {f : ℝ → E → E}
    (hf : LocalODEField univ f)
    (hbdd : ∀ a b R : ℝ, ∃ M : ℝ, ∀ t ∈ Icc a b, ∀ x : E, ‖x‖ ≤ R → ‖f t x‖ ≤ M)
    {t₀ T : ℝ} {x₀ : E} (hmax : maximalMaxTime univ f t₀ x₀ = (T : EReal)) :
    Tendsto (fun t ↦ ‖maximalODESol univ f t₀ x₀ t‖) (𝓝[<] T) atTop := by
  have h_ex := maximal_local_ode_existence hf (mem_univ (t₀, x₀))
  have ht₀_lt : t₀ < T := by
    have := h_ex.2.1
    rwa [hmax, EReal.coe_lt_coe_iff] at this
  rw [Filter.tendsto_atTop]
  intro R
  by_contra hnot
  have hfreq : ∃ᶠ t in 𝓝[<] T, ‖maximalODESol univ f t₀ x₀ t‖ < max R 0 := by
    rw [Filter.not_eventually] at hnot
    exact hnot.mono fun t ht ↦ (lt_of_not_ge ht).trans_le (le_max_left R 0)
  let R₁ := max R 0 + 1
  obtain ⟨M₀, hM₀⟩ := hbdd t₀ T R₁
  let M := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hm : Ioo (max t₀ (T - 1 / (2 * M))) T ∈ 𝓝[<] T :=
    Ioo_mem_nhdsLT (max_lt ht₀_lt (by linarith [show (0 : ℝ) < 1 / (2 * M) by positivity]))
  obtain ⟨t₁, ht₁_mem, ht₁_norm⟩ := Filter.frequently_iff.mp hfreq hm
  have ht₁_t₀ : t₀ < t₁ := (le_max_left _ _).trans_lt ht₁_mem.1
  have ht₁_T : t₁ < T := ht₁_mem.2
  have h_gap : T - t₁ < 1 / (2 * M) := by linarith [le_max_right t₀ (T - 1 / (2 * M)), ht₁_mem.1]
  let sol := maximalODESol univ f t₀ x₀
  have hsol_der : ∀ s ∈ Ico t₁ T, HasDerivAt sol (f s (sol s)) s := fun s hs ↦
    (h_ex.2.2.2.1 s (h_ex.1.trans (EReal.coe_lt_coe_iff.mpr (ht₁_t₀.trans_le hs.1)))
      (by rw [hmax, EReal.coe_lt_coe_iff]; exact hs.2)).2
  have hsol_bdd : ∀ s ∈ Ico t₁ T, ‖sol s‖ ≤ R₁ := by
    intro s hs
    by_contra hbig
    set B : Set ℝ := {u ∈ Icc t₁ s | R₁ ≤ ‖sol u‖}
    have hB_ne : B.Nonempty := ⟨s, ⟨hs.1, le_rfl⟩, (not_le.mp hbig).le⟩
    have hB_bdd : BddBelow B := ⟨t₁, fun _ h ↦ h.1.1⟩
    set u₀ := sInf B
    have hu₀_ge : t₁ ≤ u₀ := le_csInf hB_ne fun _ h ↦ h.1.1
    have hu₀_le : u₀ ≤ s := csInf_le hB_bdd ⟨⟨hs.1, le_rfl⟩, (not_le.mp hbig).le⟩
    have hu₀_cont : ContinuousOn sol (Icc t₁ s) := fun u hu ↦
      (hsol_der u ⟨hu.1, hu.2.trans_lt hs.2⟩).continuousAt.continuousWithinAt
    have hB_closed : IsClosed B := by
      have : B = {u ∈ Icc t₁ s | sol u ∈ {x : E | R₁ ≤ ‖x‖}} := rfl
      rw [this]
      exact hu₀_cont.preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Ici.preimage continuous_norm)
    have hu₀_mem : u₀ ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
    have h_on : ∀ u ∈ Ico t₁ u₀, ‖sol u‖ ≤ R₁ := fun u hu ↦ by
      by_contra hgt
      exact (not_lt.mpr (csInf_le hB_bdd ⟨⟨hu.1, hu.2.le.trans hu₀_le⟩, (not_le.mp hgt).le⟩)) hu.2
    have h_cc : ∀ u ∈ Icc t₁ u₀, ‖sol u‖ ≤ R₁ := fun u hu ↦ by
      rcases eq_or_lt_of_le hu.2 with hu_eq | hlt
      · by_cases htu : t₁ = u
        · rw [← htu]; linarith
        · have htu_lt : t₁ < u := lt_of_le_of_ne (hu_eq ▸ hu₀_ge) htu
          have hlim : Tendsto (fun z ↦ ‖sol z‖) (𝓝[<] u) (𝓝 ‖sol u‖) :=
            (hsol_der u ⟨hu.1, (hu_eq ▸ hu₀_le).trans_lt hs.2⟩).continuousAt.norm.tendsto.mono_left
              nhdsWithin_le_nhds
          have hev : ∀ᶠ z in 𝓝[<] u, ‖sol z‖ ≤ R₁ :=
            Filter.Eventually.mono (Ico_mem_nhdsLT htu_lt) fun z hz ↦
              h_on z ⟨hz.1, hz.2.trans_le (hu_eq ▸ le_rfl)⟩
          exact le_of_tendsto hlim hev
      · exact h_on u ⟨hu.1, hlt⟩
    have hmvi := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := sol) (f' := fun u ↦ f u (sol u)) (s := Icc t₁ u₀) (C := M)
      (fun u hu ↦ (hsol_der u ⟨hu.1, hu.2.trans_lt (hu₀_le.trans_lt hs.2)⟩).hasDerivWithinAt)
      (fun u hu ↦ (hM₀ u ⟨ht₁_t₀.le.trans hu.1, hu.2.trans (hu₀_le.trans hs.2.le)⟩ (sol u)
        (h_cc u hu)).trans (le_max_left M₀ 1))
      (convex_Icc _ _) (left_mem_Icc.mpr hu₀_ge) (right_mem_Icc.mpr hu₀_ge)
    have h_diff_norm : ‖u₀ - t₁‖ ≤ T - t₁ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu₀_ge)]
      linarith [hu₀_le, hs.2]
    have h_half : M * (T - t₁) < 1 / 2 := by
      calc M * (T - t₁) < M * (1 / (2 * M)) := mul_lt_mul_of_pos_left h_gap hM_pos
        _ = 1 / 2 := by field_simp [hM_pos.ne']
    have h_norm_u₀ : ‖sol u₀‖ < R₁ := by
      have htri := norm_le_norm_add_norm_sub' (sol u₀) (sol t₁)
      have h1 : ‖sol u₀ - sol t₁‖ < 1 / 2 :=
        hmvi.trans_lt ((mul_le_mul_of_nonneg_left h_diff_norm hM_pos.le).trans_lt h_half)
      linarith [ht₁_norm, htri]
    linarith [hu₀_mem.2]
  have hsol_lip : ∀ u ∈ Ico t₁ T, ∀ v ∈ Ico t₁ T, ‖sol v - sol u‖ ≤ M * |v - u| := by
    intro u hu v hv
    have hmvi := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := sol) (f' := fun w ↦ f w (sol w)) (s := Ico t₁ T) (C := M)
      (fun w hw ↦ (hsol_der w hw).hasDerivWithinAt)
      (fun w hw ↦ (hM₀ w ⟨ht₁_t₀.le.trans hw.1, hw.2.le⟩ (sol w)
        (hsol_bdd w hw)).trans (le_max_left M₀ 1))
      (convex_Ico _ _) hu hv
    simpa [Real.norm_eq_abs] using hmvi
  let seq : ℕ → ℝ := fun n ↦ max t₁ (T - (n + 1 : ℝ)⁻¹)
  have hseq_mem : ∀ n, seq n ∈ Ico t₁ T := fun n ↦
    ⟨le_max_left _ _, max_lt ht₁_T (by linarith [show (0 : ℝ) < (n + 1 : ℝ)⁻¹ by positivity])⟩
  have hseq_lim : Tendsto seq atTop (𝓝 T) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hinv : (n + 1 : ℝ)⁻¹ ≤ 1 / (N + 1 : ℝ) := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hseq_mem n).2), neg_sub]
    linarith [le_max_right t₁ (T - (n + 1 : ℝ)⁻¹)]
  have hcauchy : CauchySeq (fun n ↦ sol (seq n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hM_pos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm1 : T - 1 / (N + 1 : ℝ) ≤ seq m := by
      have hinv : (m + 1 : ℝ)⁻¹ ≤ 1 / (N + 1 : ℝ) := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
      exact le_trans (by linarith) (le_max_right t₁ (T - (m + 1 : ℝ)⁻¹))
    have hn1 : T - 1 / (N + 1 : ℝ) ≤ seq n := by
      have hinv : (n + 1 : ℝ)⁻¹ ≤ 1 / (N + 1 : ℝ) := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      exact le_trans (by linarith) (le_max_right t₁ (T - (n + 1 : ℝ)⁻¹))
    have hdiff : |seq m - seq n| < 1 / (N + 1 : ℝ) := by
      rw [abs_sub_lt_iff]
      exact ⟨by linarith [(hseq_mem m).2], by linarith [(hseq_mem n).2]⟩
    rw [dist_eq_norm]
    calc ‖sol (seq m) - sol (seq n)‖ ≤ M * |seq m - seq n| := hsol_lip _ (hseq_mem n) _ (hseq_mem m)
      _ < M * (1 / (N + 1 : ℝ)) := mul_lt_mul_of_pos_left hdiff hM_pos
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hN hM_pos
      _ = ε := by field_simp [hM_pos.ne']
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine contradict_maximalMaxTime_of_near hf hmax (mem_univ (T, xStar))
    fun δ₀ hδ₀ r₀ hr₀ ↦ ?_
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hseq_lim (min δ₀ (T - t₁))
    (lt_min hδ₀ (sub_pos.mpr ht₁_T))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hxStar r₀ hr₀
  let N := max N₁ N₂
  have htN : T - δ₀ < seq N := by
    have h1 := hN₁ N (le_max_left _ _)
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hseq_mem N).2), neg_sub] at h1
    linarith [min_le_left δ₀ (T - t₁)]
  exact ⟨seq N, ⟨max_lt (ht₁_t₀.trans_le (hseq_mem N).1) htN, (hseq_mem N).2⟩,
    hN₂ N (le_max_right _ _)⟩

/-- **Autonomous open-domain local semiflow law** ([coddington1955]).
For an autonomous locally Lipschitz field `a : E → E` on an open set `U ⊆ E`, the maximal forward
flow `maximalODESol (univ ×ˢ U) (fun _ ↦ a) 0` satisfies the exact semigroup identity on the
joint domain of maximal forward times. -/
@[main_result, cite coddington1955
  "Chapter 1, Autonomous open-domain local semiflow law"]
theorem localFlow_semigroup_law {U : Set E} {a : E → E}
    (hf : LocalODEField (univ ×ˢ U) (fun _ x ↦ a x)) {x₀ : E} (hx₀ : x₀ ∈ U)
    {t s : ℝ} (ht0 : 0 ≤ t) (ht_max : (t : EReal) < maximalMaxTime (univ ×ˢ U) (fun _ ↦ a) 0 x₀)
    (hs0 : 0 ≤ s) :
    (((s + t : ℝ) : EReal) < maximalMaxTime (univ ×ˢ U) (fun _ ↦ a) 0 x₀ ↔
      (s : EReal) <
        maximalMaxTime (univ ×ˢ U) (fun _ ↦ a) 0 (maximalODESol (univ ×ˢ U) (fun _ ↦ a) 0 x₀ t)) ∧
    (((s + t : ℝ) : EReal) < maximalMaxTime (univ ×ˢ U) (fun _ ↦ a) 0 x₀ →
      maximalODESol (univ ×ˢ U) (fun _ ↦ a) 0 x₀ (s + t) =
        maximalODESol (univ ×ˢ U) (fun _ ↦ a) 0
          (maximalODESol (univ ×ˢ U) (fun _ ↦ a) 0 x₀ t) s) := by
  let Ω : Set (ℝ × E) := univ ×ˢ U
  let F : ℝ → E → E := fun _ ↦ a
  let xt := maximalODESol Ω F 0 x₀ t
  have h_ex₀ := maximal_local_ode_existence hf (⟨mem_univ 0, hx₀⟩ : (0, x₀) ∈ Ω)
  have hxt_mem : xt ∈ U :=
    (h_ex₀.2.2.2.1 t (h_ex₀.1.trans_le (EReal.coe_le_coe_iff.mpr ht0)) ht_max).1.2
  have h_ex_t := maximal_local_ode_existence hf (⟨mem_univ 0, hxt_mem⟩ : (0, xt) ∈ Ω)
  have h_iff : (((s + t : ℝ) : EReal) < maximalMaxTime Ω F 0 x₀ ↔
      (s : EReal) < maximalMaxTime Ω F 0 xt) := by
    constructor
    · intro hst
      obtain ⟨c, d, γ, hγ, hst_mem⟩ := exists_localSol_covering hf
        (h_ex₀.1.trans_le (EReal.coe_le_coe_iff.mpr (by linarith))) hst
      let γ_shift : ℝ → E := fun u ↦ γ (u + t)
      have h_eq_t : γ t = xt := (maximalODESol_eq_of_isLocalODESol hf hγ
        ⟨hγ.1.trans_le ht0, by linarith [hst_mem.2]⟩).symm
      have h_shift : IsLocalODESol Ω F 0 xt (c - t) (d - t) γ_shift := by
        refine ⟨by linarith [hγ.1], by linarith [hst_mem.2], by simpa [γ_shift] using h_eq_t,
          fun u hu ↦ ?_⟩
        have hut : u + t ∈ Ioo c d := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        refine ⟨⟨mem_univ u, (hγ.2.2.2 (u + t) hut).1.2⟩, ?_⟩
        have hcomp := ((hγ.2.2.2 (u + t) hut).2).scomp u ((hasDerivAt_id u).add_const t)
        simpa [γ_shift, Function.comp_def, smul_eq_mul, one_mul, F] using hcomp
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith [hst_mem.2]))
        (h_ex_t.2.2.2.2 (c - t) (d - t) γ_shift h_shift).2.1
    · intro hs_max
      obtain ⟨a₁, b₁, γ₁, hγ₁, ht_mem₁⟩ := exists_localSol_covering hf
        (h_ex₀.1.trans_le (EReal.coe_le_coe_iff.mpr ht0)) ht_max
      obtain ⟨a₂, b₂, γ₂, hγ₂, hs_mem₂⟩ := exists_localSol_covering hf
        (h_ex_t.1.trans_le (EReal.coe_le_coe_iff.mpr hs0)) hs_max
      let γ₂_shift : ℝ → E := fun u ↦ γ₂ (u - t)
      have hγ₁_eq : γ₁ t = xt := (maximalODESol_eq_of_isLocalODESol hf hγ₁ ht_mem₁).symm
      have h_shift2 : IsLocalODESol Ω F t (γ₁ t) (a₂ + t) (b₂ + t) γ₂_shift := by
        refine ⟨by linarith [hγ₂.1], by linarith [hγ₂.2.1], ?_, fun u hu ↦ ?_⟩
        · dsimp only [γ₂_shift, xt] at hγ₁_eq ⊢
          rw [sub_self, hγ₂.2.2.1, hγ₁_eq]
        · have hut : u - t ∈ Ioo a₂ b₂ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
          refine ⟨⟨mem_univ u, (hγ₂.2.2.2 (u - t) hut).1.2⟩, ?_⟩
          have hcomp := ((hγ₂.2.2.2 (u - t) hut).2).scomp u ((hasDerivAt_id u).sub_const t)
          simpa [γ₂_shift, Function.comp_def, smul_eq_mul, one_mul, F] using hcomp
      by_cases ht_pos : 0 < t
      · have ht_in : t ∈ Ioo (max 0 (a₂ + t)) (min b₁ (b₂ + t)) :=
          ⟨max_lt ht_pos (by linarith [hγ₂.1]), lt_min ht_mem₁.2 (by linarith [hγ₂.2.1])⟩
        obtain ⟨γ_ext, hγ_ext⟩ := extend_localODESol_right hf hγ₁ h_shift2 ht_in
        exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith [hs_mem₂.2]))
          (h_ex₀.2.2.2.2 a₁ (b₂ + t) γ_ext hγ_ext).2.1
      · have ht0' : t = 0 := le_antisymm (not_lt.mp ht_pos) ht0
        have hxt0 : xt = x₀ := by dsimp [xt]; rw [ht0']; exact h_ex₀.2.2.1
        simpa [ht0', hxt0] using hs_max
  refine ⟨h_iff, fun hst ↦ ?_⟩
  obtain ⟨c, d, γ, hγ, hst_mem⟩ := exists_localSol_covering hf
    (h_ex₀.1.trans_le (EReal.coe_le_coe_iff.mpr (by linarith))) hst
  let γ_shift : ℝ → E := fun u ↦ γ (u + t)
  have h_eq_t : γ t = xt := (maximalODESol_eq_of_isLocalODESol hf hγ
    ⟨hγ.1.trans_le ht0, by linarith [hst_mem.2]⟩).symm
  have h_shift : IsLocalODESol Ω F 0 xt (c - t) (d - t) γ_shift := by
    refine ⟨by linarith [hγ.1], by linarith [hst_mem.2], by simpa [γ_shift] using h_eq_t,
      fun u hu ↦ ?_⟩
    have hut : u + t ∈ Ioo c d := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine ⟨⟨mem_univ u, (hγ.2.2.2 (u + t) hut).1.2⟩, ?_⟩
    have hcomp := ((hγ.2.2.2 (u + t) hut).2).scomp u ((hasDerivAt_id u).add_const t)
    simpa [γ_shift, Function.comp_def, smul_eq_mul, one_mul, F] using hcomp
  rw [maximalODESol_eq_of_isLocalODESol hf hγ hst_mem,
    maximalODESol_eq_of_isLocalODESol hf h_shift ⟨by linarith [hγ.1], by linarith [hst_mem.2]⟩]

end Complete

end LocalODE

section LocalCaratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A vector field `f : ℝ → E → E` is locally Carathéodory-Lipschitz on an open set `U ⊆ E` if
every `(t₀, x₀) ∈ ℝ × U` admits a cylinder `[t₀ - δ, t₀ + δ] × closedBall x₀ r ⊆ ℝ × U`
with `L¹` local Lipschitz weight `k`, `L¹` envelope `m`, and sectionwise a.e. strong
measurability in time. -/
structure IsLocalCaratheodoryOn (U : Set E) (f : ℝ → E → E) : Prop where
  isOpen : IsOpen U
  exists_local_box : ∀ ⦃t₀ : ℝ⦄ ⦃x₀ : E⦄, x₀ ∈ U →
    ∃ δ > 0, ∃ r > 0, ∃ k m : ℝ → ℝ,
      closedBall x₀ r ⊆ U ∧
      IntegrableOn k (Icc (t₀ - δ) (t₀ + δ)) ∧
      (∀ᵐ s ∂volume.restrict (Icc (t₀ - δ) (t₀ + δ)), 0 ≤ k s) ∧
      IntegrableOn m (Icc (t₀ - δ) (t₀ + δ)) ∧
      (∀ y ∈ closedBall x₀ r,
        AEStronglyMeasurable (fun s ↦ f s y) (volume.restrict (Icc (t₀ - δ) (t₀ + δ)))) ∧
      (∀ᵐ s ∂volume.restrict (Icc (t₀ - δ) (t₀ + δ)), ∀ y ∈ closedBall x₀ r, ‖f s y‖ ≤ m s) ∧
      (∀ᵐ s ∂volume.restrict (Icc (t₀ - δ) (t₀ + δ)), ∀ y ∈ closedBall x₀ r, ∀ z ∈ closedBall x₀ r,
        ‖f s y - f s z‖ ≤ k s * ‖y - z‖)

/-- Forward Carathéodory solution on `[t₀, b]` staying inside `U`. -/
def IsLocalCaratheodorySol (U : Set E) (f : ℝ → E → E) (t₀ b : ℝ) (x₀ : E) (γ : ℝ → E) :
    Prop :=
  t₀ < b ∧ AbsolutelyContinuousOnInterval γ t₀ b ∧ γ t₀ = x₀ ∧
  (∀ t ∈ Icc t₀ b, γ t ∈ U) ∧
  (∀ᵐ t ∂volume.restrict (Icc t₀ b), HasDerivAt γ (f t (γ t)) t)

omit [CompleteSpace E] in
private lemma caratheodory_retract_box {f : ℝ → E → E}
    {t_c a b : ℝ} {x_c : E} {δ r : ℝ} (hr : 0 < r) {k m : ℝ → ℝ}
    (hk_int : IntegrableOn k (Icc (t_c - δ) (t_c + δ)))
    (hk_nn : ∀ᵐ s ∂volume.restrict (Icc (t_c - δ) (t_c + δ)), 0 ≤ k s)
    (hm_int : IntegrableOn m (Icc (t_c - δ) (t_c + δ)))
    (hf_meas : ∀ y ∈ closedBall x_c r,
      AEStronglyMeasurable (fun s ↦ f s y) (volume.restrict (Icc (t_c - δ) (t_c + δ))))
    (hm_bd : ∀ᵐ s ∂volume.restrict (Icc (t_c - δ) (t_c + δ)),
      ∀ y ∈ closedBall x_c r, ‖f s y‖ ≤ m s)
    (hlip : ∀ᵐ s ∂volume.restrict (Icc (t_c - δ) (t_c + δ)),
      ∀ y ∈ closedBall x_c r, ∀ z ∈ closedBall x_c r, ‖f s y - f s z‖ ≤ k s * ‖y - z‖)
    (hab : a ≤ b) (ha : t_c - δ ≤ a) (hb : b ≤ t_c + δ) :
    IsCaratheodoryLipschitzOn (fun s y ↦ f s (retractBall x_c r y)) a b (fun s ↦ 2 * k s) := by
  have hsub_t : Icc a b ⊆ Icc (t_c - δ) (t_c + δ) := Icc_subset_Icc ha hb
  refine ⟨hab, (hk_int.mono_set hsub_t).const_mul 2, ?_, ?_, ?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Icc] at hk_nn ⊢
    exact hk_nn.mono fun s hs h ↦ mul_nonneg zero_le_two (hs (hsub_t h))
  · intro y
    exact (hf_meas (retractBall x_c r y) (retractBall_mem_closedBall hr.le)).mono_measure
      (Measure.restrict_mono hsub_t le_rfl)
  · have hm_meas : AEStronglyMeasurable (fun s ↦ f s (retractBall x_c r 0))
        (volume.restrict (Icc a b)) :=
      (hf_meas (retractBall x_c r 0) (retractBall_mem_closedBall hr.le)).mono_measure
        (Measure.restrict_mono hsub_t le_rfl)
    refine Integrable.mono (hm_int.mono_set hsub_t) hm_meas ?_
    rw [ae_restrict_iff' measurableSet_Icc] at hm_bd ⊢
    exact hm_bd.mono fun s hs h ↦
      (hs (hsub_t h) _ (retractBall_mem_closedBall hr.le)).trans (le_abs_self _)
  · have hret := lipschitzWith_retractBall x_c hr.le
    rw [ae_restrict_iff' measurableSet_Icc] at hk_nn hlip ⊢
    filter_upwards [hk_nn, hlip] with s hk0 hs h y z
    have hy_mem := retractBall_mem_closedBall (x₁ := x_c) (y := y) hr.le
    have hz_mem := retractBall_mem_closedBall (x₁ := x_c) (y := z) hr.le
    calc ‖f s (retractBall x_c r y) - f s (retractBall x_c r z)‖
        ≤ k s * ‖retractBall x_c r y - retractBall x_c r z‖ := hs (hsub_t h) _ hy_mem _ hz_mem
      _ ≤ k s * (2 * ‖y - z‖) := by
          have hdist := hret.dist_le_mul y z
          rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat] at hdist
          exact mul_le_mul_of_nonneg_left hdist (hk0 (hsub_t h))
      _ = (2 * k s) * ‖y - z‖ := by ring

/-- **Local Carathéodory existence on open Banach sets** ([coddington1955]).
Given `IsLocalCaratheodoryOn U f`, `x₀ ∈ U`, and `t₀ : ℝ`, constructs `δ₁ > 0` and a local
forward Carathéodory solution on `[t₀, t₀ + δ₁]` remaining inside `U` via radial ball retraction
and the global Bielecki engine `IsCaratheodoryLipschitzOn.forwardSol`. -/
@[main_result, cite coddington1955
  "Chapter 2, Theorem 1.3, Local Carathéodory existence on open Banach sets"]
theorem caratheodory_local_existence_on_open {U : Set E} {f : ℝ → E → E}
    (hf : IsLocalCaratheodoryOn U f) (t₀ : ℝ) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ δ₁ > 0, ∃ γ : ℝ → E, IsLocalCaratheodorySol U f t₀ (t₀ + δ₁) x₀ γ := by
  obtain ⟨δ, hδ, r, hr, k, m, hsub, hk_int0, hk_nn0, hm_int0, hf_meas0, hm_bd0, hlip0⟩ :=
    hf.exists_local_box (t₀ := t₀) hx₀
  have hsub_t : Icc t₀ (t₀ + δ) ⊆ Icc (t₀ - δ) (t₀ + δ) := Icc_subset_Icc_left (by linarith)
  have hm_int : IntegrableOn m (Icc t₀ (t₀ + δ)) := hm_int0.mono_set hsub_t
  have hm_bd : ∀ᵐ s ∂volume.restrict (Icc t₀ (t₀ + δ)), ∀ y ∈ closedBall x₀ r, ‖f s y‖ ≤ m s :=
    (ae_restrict_iff' measurableSet_Icc).mpr
      (((ae_restrict_iff' measurableSet_Icc).mp hm_bd0).mono fun s hs h ↦ hs (hsub_t h))
  let ftilde : ℝ → E → E := fun s y ↦ f s (retractBall x₀ r y)
  have hcar : IsCaratheodoryLipschitzOn ftilde t₀ (t₀ + δ) (fun s ↦ 2 * k s) :=
    caratheodory_retract_box hr hk_int0 hk_nn0 hm_int0 hf_meas0 hm_bd0 hlip0 (by linarith)
      (by linarith) le_rfl
  let γ := hcar.forwardSol x₀
  have hm_uIcc : IntegrableOn m (uIcc t₀ (t₀ + δ)) := by
    rwa [uIcc_of_le (by linarith : t₀ ≤ t₀ + δ)]
  have hcont_int : ContinuousOn (fun t ↦ ∫ s in t₀..t, m s) (Icc t₀ (t₀ + δ)) := by
    have := intervalIntegral.continuousOn_primitive_interval hm_uIcc
    rwa [uIcc_of_le (by linarith : t₀ ≤ t₀ + δ)] at this
  have hlim_int : Tendsto (fun t ↦ ∫ s in t₀..t, m s) (𝓝[Icc t₀ (t₀ + δ)] t₀) (𝓝 0) := by
    simpa [intervalIntegral.integral_same] using
      (hcont_int t₀ (left_mem_Icc.mpr (by linarith))).tendsto
  obtain ⟨η, hη, hη_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hlim_int (Metric.ball_mem_nhds 0 hr))
  let δ₁ := min δ (η / 2)
  have hδ₁ : 0 < δ₁ := lt_min hδ (by positivity)
  have hsub_ic : Icc t₀ (t₀ + δ₁) ⊆ Icc t₀ (t₀ + δ) :=
    Icc_subset_Icc_right (by linarith [min_le_left δ (η / 2)])
  have hγ_ball : ∀ t ∈ Icc t₀ (t₀ + δ₁), γ t ∈ closedBall x₀ r := fun t ht ↦ by
    rw [mem_closedBall, dist_eq_norm]
    have ht_cc : t ∈ Icc t₀ (t₀ + δ) := hsub_ic ht
    have h_eq : γ t = x₀ + ∫ s in t₀..t, ftilde s (γ s) :=
      hcar.forwardSol_eq_add_intervalIntegral x₀ t ht_cc
    have hf_int : IntegrableOn (fun s ↦ ftilde s (γ s)) (Icc t₀ t) :=
      (hcar.integrableOn_comp (hcar.continuousOn_forwardSol x₀)).mono_set
        (Icc_subset_Icc_right ht_cc.2)
    have hm_int_t : IntegrableOn m (Icc t₀ t) := hm_int.mono_set (Icc_subset_Icc_right ht_cc.2)
    have hnorm_int : ‖γ t - x₀‖ ≤ ∫ s in t₀..t, m s := by
      rw [h_eq, add_sub_cancel_left]
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
        (intervalIntegral.integral_mono_ae_restrict ht.1
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hf_int.norm)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hm_int_t) ?_)
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hm_bd] with s hs_bd hst
      exact hs_bd (Icc_subset_Icc_right ht_cc.2 hst) _ (retractBall_mem_closedBall hr.le)
    have ht_η : t ∈ Metric.ball t₀ η ∩ Icc t₀ (t₀ + δ) := by
      refine ⟨Metric.mem_ball.mpr ?_, ht_cc⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2, min_le_right δ (η / 2)]
    have h_lt : ‖(∫ s in t₀..t, m s) - 0‖ < r := by
      have := hη_ball ht_η
      simpa [Metric.mem_ball, dist_eq_norm] using this
    rw [sub_zero, Real.norm_eq_abs] at h_lt
    exact hnorm_int.trans ((le_abs_self _).trans h_lt.le)
  refine ⟨δ₁, hδ₁, γ, ⟨by linarith, ?_, hcar.forwardSol_initial x₀, fun t ht ↦
      hsub (hγ_ball t ht), ?_⟩⟩
  · exact (hcar.absolutelyContinuousOnInterval_forwardSol x₀).mono (by
      rw [uIcc_of_le (by linarith : t₀ ≤ t₀ + δ₁), uIcc_of_le (by linarith : t₀ ≤ t₀ + δ)]
      exact hsub_ic)
  · have hae := hcar.forwardSol_ae_hasDerivAt x₀
    rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
    filter_upwards [hae] with t ht ht₁
    have hder := ht (hsub_ic ht₁)
    have : ftilde t (γ t) = f t (γ t) := by simp [ftilde, retractBall_of_mem (hγ_ball t ht₁)]
    rwa [this] at hder

private lemma eqOn_of_isLocalCaratheodorySol {U : Set E} {f : ℝ → E → E}
    (hf : IsLocalCaratheodoryOn U f) {t₀ b₁ b₂ : ℝ} {x₀ : E} {γ₁ γ₂ : ℝ → E}
    (hγ₁ : IsLocalCaratheodorySol U f t₀ b₁ x₀ γ₁)
    (hγ₂ : IsLocalCaratheodorySol U f t₀ b₂ x₀ γ₂) :
    EqOn γ₁ γ₂ (Icc t₀ (min b₁ b₂)) := by
  by_contra hnot
  set S : Set ℝ := {t ∈ Icc t₀ (min b₁ b₂) | γ₁ t ≠ γ₂ t}
  have hS_ne : S.Nonempty := by
    obtain ⟨t, ht, hne⟩ := Set.not_subset.mp hnot
    exact ⟨t, ht, hne⟩
  have hS_bdd : BddBelow S := ⟨t₀, fun _ h ↦ h.1.1⟩
  set s := sInf S
  have hs_ge : t₀ ≤ s := le_csInf hS_ne fun _ h ↦ h.1.1
  obtain ⟨t_w, ht_w, htw_ne⟩ := hS_ne
  have hs_le : s ≤ min b₁ b₂ := (csInf_le hS_bdd ⟨ht_w, htw_ne⟩).trans ht_w.2
  have h1c : ContinuousOn γ₁ (Icc t₀ (min b₁ b₂)) := by
    have := hγ₁.2.1.continuousOn
    rw [uIcc_of_le hγ₁.1.le] at this
    exact this.mono (Icc_subset_Icc_right (min_le_left _ _))
  have h2c : ContinuousOn γ₂ (Icc t₀ (min b₁ b₂)) := by
    have := hγ₂.2.1.continuousOn
    rw [uIcc_of_le hγ₂.1.le] at this
    exact this.mono (Icc_subset_Icc_right (min_le_right _ _))
  have hs_eq : γ₁ s = γ₂ s := by
    by_cases hst₀ : s = t₀
    · rw [hst₀, hγ₁.2.2.1, hγ₂.2.2.1]
    · have hst₀_lt : t₀ < s := lt_of_le_of_ne hs_ge (Ne.symm hst₀)
      have h_agree : ∀ u ∈ Ico t₀ s, γ₁ u = γ₂ u := fun u hu ↦ by
        by_contra hne
        exact (not_lt.mpr (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans hs_le⟩, hne⟩)) hu.2
      have hsub_ico : Ico t₀ s ⊆ Icc t₀ (min b₁ b₂) := fun _ hu ↦ ⟨hu.1, hu.2.le.trans hs_le⟩
      have h1lim : Tendsto γ₁ (𝓝[<] s) (𝓝 (γ₁ s)) :=
        (h1c s ⟨hs_ge, hs_le⟩).mono_left
          (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Filter.Eventually.mono
            (Ico_mem_nhdsLT hst₀_lt) hsub_ico)))
      have h2lim : Tendsto γ₂ (𝓝[<] s) (𝓝 (γ₂ s)) :=
        (h2c s ⟨hs_ge, hs_le⟩).mono_left
          (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Filter.Eventually.mono
            (Ico_mem_nhdsLT hst₀_lt) hsub_ico)))
      have hev : ∀ᶠ u in 𝓝[<] s, γ₁ u = γ₂ u :=
        Filter.Eventually.mono (Ico_mem_nhdsLT hst₀_lt) h_agree
      exact tendsto_nhds_unique (h1lim.congr' hev) h2lim
  have hs_lt : s < min b₁ b₂ := by
    by_contra hge
    have hs_eq_min : s = min b₁ b₂ := le_antisymm hs_le (not_lt.mp hge)
    have ht_w_eq : t_w = s := le_antisymm (hs_eq_min ▸ ht_w.2) (csInf_le hS_bdd ⟨ht_w, htw_ne⟩)
    exact htw_ne (ht_w_eq ▸ hs_eq)
  have hs_U : γ₁ s ∈ U := hγ₁.2.2.2.1 s ⟨hs_ge, hs_le.trans (min_le_left _ _)⟩
  obtain ⟨δ, hδ, r, hr, k, m, hsub, hk_int, hk_nn, hm_int, hf_meas, hm_bd, hlip⟩ :=
    hf.exists_local_box (t₀ := s) hs_U
  obtain ⟨ε₁, hε₁, hε₁_ball⟩ := Metric.continuousWithinAt_iff.mp
    (h1c s ⟨hs_ge, hs_le⟩) r hr
  obtain ⟨ε₂, hε₂, hε₂_ball⟩ := Metric.continuousWithinAt_iff.mp
    (h2c s ⟨hs_ge, hs_le⟩) r hr
  let η := min (δ / 2) (min ((min b₁ b₂ - s) / 2) (min (ε₁ / 2) (ε₂ / 2)))
  have hη : 0 < η := by positivity
  have hη_le : η ≤ (min b₁ b₂ - s) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hIcc_min : Icc s (s + η) ⊆ Icc t₀ (min b₁ b₂) := fun u hu ↦
    ⟨hs_ge.trans hu.1, hu.2.trans (by linarith)⟩
  have hIcc_δ₁ : s - δ ≤ s := by linarith
  have hη_δ : η ≤ δ / 2 := min_le_left _ _
  have hIcc_δ₂ : s + η ≤ s + δ := by linarith
  have hcar : IsCaratheodoryLipschitzOn (fun u y ↦ f u (retractBall (γ₁ s) r y))
      s (s + η) (fun u ↦ 2 * k u) :=
    caratheodory_retract_box hr hk_int hk_nn hm_int hf_meas hm_bd hlip
      (by linarith : s ≤ s + η) hIcc_δ₁ hIcc_δ₂
  have h1_ball : ∀ u ∈ Icc s (s + η), γ₁ u ∈ closedBall (γ₁ s) r := fun u hu ↦ by
    rw [mem_closedBall]
    have hdu : dist u s < ε₁ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      have h1 : η ≤ ε₁ / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith [hu.2]
    exact (hε₁_ball (hIcc_min hu) hdu).le
  have h2_ball : ∀ u ∈ Icc s (s + η), γ₂ u ∈ closedBall (γ₁ s) r := fun u hu ↦ by
    rw [mem_closedBall, hs_eq]
    have hdu : dist u s < ε₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      have h1 : η ≤ ε₂ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith [hu.2]
    exact (hε₂_ball (hIcc_min hu) hdu).le
  have h1_ac : AbsolutelyContinuousOnInterval γ₁ s (s + η) := by
    refine hγ₁.2.1.mono ?_
    rw [uIcc_of_le (by linarith : s ≤ s + η), uIcc_of_le hγ₁.1.le]
    exact fun u hu ↦ ⟨(hIcc_min hu).1, (hIcc_min hu).2.trans (min_le_left _ _)⟩
  have h2_ac : AbsolutelyContinuousOnInterval γ₂ s (s + η) := by
    refine hγ₂.2.1.mono ?_
    rw [uIcc_of_le (by linarith : s ≤ s + η), uIcc_of_le hγ₂.1.le]
    exact fun u hu ↦ ⟨(hIcc_min hu).1, (hIcc_min hu).2.trans (min_le_right _ _)⟩
  have h1_der : ∀ᵐ u ∂volume.restrict (Icc s (s + η)),
      HasDerivAt γ₁ (f u (retractBall (γ₁ s) r (γ₁ u))) u := by
    have hsub1 : Icc s (s + η) ⊆ Icc t₀ b₁ :=
      fun u hu ↦ ⟨(hIcc_min hu).1, (hIcc_min hu).2.trans (min_le_left _ _)⟩
    have hae := (ae_restrict_iff' measurableSet_Icc).mp hγ₁.2.2.2.2
    rw [ae_restrict_iff' measurableSet_Icc]
    exact hae.mono fun u hu h ↦ by
      have hd := hu (hsub1 h)
      rwa [retractBall_of_mem (h1_ball u h)]
  have h2_der : ∀ᵐ u ∂volume.restrict (Icc s (s + η)),
      HasDerivAt γ₂ (f u (retractBall (γ₁ s) r (γ₂ u))) u := by
    have hsub2 : Icc s (s + η) ⊆ Icc t₀ b₂ :=
      fun u hu ↦ ⟨(hIcc_min hu).1, (hIcc_min hu).2.trans (min_le_right _ _)⟩
    have hae := (ae_restrict_iff' measurableSet_Icc).mp hγ₂.2.2.2.2
    rw [ae_restrict_iff' measurableSet_Icc]
    exact hae.mono fun u hu h ↦ by
      have hd := hu (hsub2 h)
      rwa [retractBall_of_mem (h2_ball u h)]
  have heq1 := hcar.eqOn_forwardSol_of_ae_hasDerivAt h1_ac h1_der rfl
  have heq2 := hcar.eqOn_forwardSol_of_ae_hasDerivAt h2_ac h2_der hs_eq.symm
  have h_agree_η : ∀ u ∈ Icc s (s + η), γ₁ u = γ₂ u := fun u hu ↦
    (heq1 hu).trans (heq2 hu).symm
  have h_lb : s + η ≤ s := le_csInf ⟨t_w, ht_w, htw_ne⟩ fun u hu ↦ by
    by_contra hlt
    push Not at hlt
    by_cases hus : u < s
    · exact (not_lt.mpr (csInf_le hS_bdd hu)) hus
    · exact hu.2 (h_agree_η u ⟨not_lt.mp hus, hlt.le⟩)
  linarith

omit [CompleteSpace E] [NormedSpace ℝ E] in
private lemma ac_join {γ : ℝ → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : AbsolutelyContinuousOnInterval γ a b)
    (h2 : AbsolutelyContinuousOnInterval γ b c) :
    AbsolutelyContinuousOnInterval γ a c := by
  rw [absolutelyContinuousOnInterval_iff] at h1 h2 ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1'⟩ := h1 (ε / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, h2'⟩ := h2 (ε / 3) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨n, I⟩ hI hlen ↦ ?_⟩
  let I₁ : ℕ → ℝ × ℝ := fun i ↦ (min (I i).1 b, min (I i).2 b)
  let I₂ : ℕ → ℝ × ℝ := fun i ↦ (max (I i).1 b, max (I i).2 b)
  have hsub12 : ∀ {u v : ℝ}, u ∈ uIcc a c → v ∈ uIcc a c →
      min u b ∈ uIcc a b ∧ min v b ∈ uIcc a b ∧ max u b ∈ uIcc b c ∧ max v b ∈ uIcc b c := by
    intro u v hu hv
    rw [uIcc_of_le (hab.trans hbc)] at hu hv
    rw [uIcc_of_le hab, uIcc_of_le hbc]
    exact ⟨⟨le_min hu.1 hab, min_le_right _ _⟩, ⟨le_min hv.1 hab, min_le_right _ _⟩,
      ⟨le_max_right _ _, max_le hu.2 hbc⟩, ⟨le_max_right _ _, max_le hv.2 hbc⟩⟩
  have h_split : ∀ u v : ℝ,
      uIoc (min u b) (min v b) ⊆ uIoc u v ∧ uIoc (max u b) (max v b) ⊆ uIoc u v ∧
      dist (min u b) (min v b) ≤ dist u v ∧ dist (max u b) (max v b) ≤ dist u v ∧
      dist (γ u) (γ v) ≤ dist (γ (min u b)) (γ (min v b)) + dist (γ (max u b)) (γ (max v b)) := by
    intro u v
    rcases le_total u b with hub | hbu <;> rcases le_total v b with hvb | hbv
    · simp only [min_eq_left hub, min_eq_left hvb, max_eq_right hub, max_eq_right hvb,
        dist_self, add_zero, uIoc_of_le le_rfl, Ioc_self]
      exact ⟨Subset.rfl, empty_subset _, le_rfl, dist_nonneg, le_rfl⟩
    · simp only [min_eq_left hub, min_eq_right hbv, max_eq_right hub, max_eq_left hbv]
      have huv := hub.trans hbv
      refine ⟨?_, ?_, ?_, ?_, dist_triangle _ _ _⟩
      · rw [uIoc_of_le hub, uIoc_of_le huv]; exact Ioc_subset_Ioc_right hbv
      · rw [uIoc_of_le hbv, uIoc_of_le huv]; exact Ioc_subset_Ioc_left hub
      · rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hub),
          abs_of_nonpos (sub_nonpos.mpr huv)]; linarith
      · rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hbv),
          abs_of_nonpos (sub_nonpos.mpr huv)]; linarith
    · simp only [min_eq_right hbu, min_eq_left hvb, max_eq_left hbu, max_eq_right hvb]
      have hvu := hvb.trans hbu
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [uIoc_of_ge hvb, uIoc_of_ge hvu]; exact Ioc_subset_Ioc_right hbu
      · rw [uIoc_of_ge hbu, uIoc_of_ge hvu]; exact Ioc_subset_Ioc_left hvb
      · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hvb),
          abs_of_nonneg (sub_nonneg.mpr hvu)]; linarith
      · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hbu),
          abs_of_nonneg (sub_nonneg.mpr hvu)]; linarith
      · rw [add_comm]; exact dist_triangle _ _ _
    · simp only [min_eq_right hbu, min_eq_right hbv, max_eq_left hbu, max_eq_left hbv,
        dist_self, zero_add, uIoc_of_le le_rfl, Ioc_self]
      exact ⟨empty_subset _, Subset.rfl, dist_nonneg, le_rfl, le_rfl⟩
  have hI₁ : (n, I₁) ∈ AbsolutelyContinuousOnInterval.disjWithin a b :=
    ⟨fun i hi ↦ ⟨(hsub12 (hI.1 i hi).1 (hI.1 i hi).2).1, (hsub12 (hI.1 i hi).1 (hI.1 i hi).2).2.1⟩,
     fun i hi j hj hij ↦ (hI.2 hi hj hij).mono (h_split _ _).1 (h_split _ _).1⟩
  have hI₂ : (n, I₂) ∈ AbsolutelyContinuousOnInterval.disjWithin b c :=
    ⟨fun i hi ↦ ⟨(hsub12 (hI.1 i hi).1 (hI.1 i hi).2).2.2.1,
        (hsub12 (hI.1 i hi).1 (hI.1 i hi).2).2.2.2⟩,
     fun i hi j hj hij ↦ (hI.2 hi hj hij).mono (h_split _ _).2.1 (h_split _ _).2.1⟩
  have hlen₁ : ∑ i ∈ Finset.range n, dist (I₁ i).1 (I₁ i).2 < δ₁ :=
    (Finset.sum_le_sum fun i _ ↦ (h_split _ _).2.2.1).trans_lt (hlen.trans_le (min_le_left _ _))
  have hlen₂ : ∑ i ∈ Finset.range n, dist (I₂ i).1 (I₂ i).2 < δ₂ :=
    (Finset.sum_le_sum fun i _ ↦ (h_split _ _).2.2.2.1).trans_lt (hlen.trans_le (min_le_right _ _))
  calc ∑ i ∈ Finset.range n, dist (γ (I i).1) (γ (I i).2)
      ≤ ∑ i ∈ Finset.range n, (dist (γ (I₁ i).1) (γ (I₁ i).2) + dist (γ (I₂ i).1) (γ (I₂ i).2)) :=
        Finset.sum_le_sum fun i _ ↦ (h_split _ _).2.2.2.2
    _ = ∑ i ∈ Finset.range n, dist (γ (I₁ i).1) (γ (I₁ i).2) +
          ∑ i ∈ Finset.range n, dist (γ (I₂ i).1) (γ (I₂ i).2) := Finset.sum_add_distrib
    _ < ε / 3 + ε / 3 := add_lt_add (h1' (n, I₁) hI₁ hlen₁) (h2' (n, I₂) hI₂ hlen₂)
    _ < ε := by linarith

private lemma glue_caratheodory_right {U : Set E} {f : ℝ → E → E}
    (hf : IsLocalCaratheodoryOn U f) {t₀ t₁ b₁ b₂ : ℝ} {x₀ : E} {γ₁ γ₂ : ℝ → E}
    (hγ₁ : IsLocalCaratheodorySol U f t₀ b₁ x₀ γ₁)
    (hγ₂ : IsLocalCaratheodorySol U f t₁ b₂ (γ₁ t₁) γ₂)
    (ht₁ : t₁ ∈ Ico t₀ b₁) (hb : b₁ < b₂) :
    ∃ γ : ℝ → E, IsLocalCaratheodorySol U f t₀ b₂ x₀ γ := by
  let γ : ℝ → E := fun t ↦ if t ≤ t₁ then γ₁ t else γ₂ t
  have h12 : EqOn γ₁ γ₂ (Icc t₁ (min b₁ b₂)) := by
    have hγ₁_at : IsLocalCaratheodorySol U f t₁ b₁ (γ₁ t₁) γ₁ := by
      refine ⟨ht₁.2, ?_, rfl, fun t ht ↦ hγ₁.2.2.2.1 t ⟨ht₁.1.trans ht.1, ht.2⟩, ?_⟩
      · refine hγ₁.2.1.mono ?_
        rw [uIcc_of_le ht₁.2.le, uIcc_of_le hγ₁.1.le]
        exact Icc_subset_Icc_left ht₁.1
      · have hae := (ae_restrict_iff' measurableSet_Icc).mp hγ₁.2.2.2.2
        rw [ae_restrict_iff' measurableSet_Icc]
        exact hae.mono fun t ht h ↦ ht ⟨ht₁.1.trans h.1, h.2⟩
    exact eqOn_of_isLocalCaratheodorySol hf hγ₁_at hγ₂
  have ht₀_b₂ : t₀ < b₂ := hγ₁.1.trans hb
  have h_ac : AbsolutelyContinuousOnInterval γ t₀ b₂ := by
    have h1_ac : AbsolutelyContinuousOnInterval γ t₀ t₁ := by
      rcases eq_or_lt_of_le ht₁.1 with rfl | ht₀_lt
      · exact (((LipschitzWith.const (γ t₀)).lipschitzOnWith
          (s := uIcc t₀ t₀)).absolutelyContinuousOnInterval).congr fun t ht ↦ by
          rw [uIcc_self] at ht
          exact (mem_singleton_iff.mp ht).symm ▸ rfl
      · refine (hγ₁.2.1.mono ?_).congr fun t ht ↦ ?_
        · rw [uIcc_of_le ht₀_lt.le, uIcc_of_le hγ₁.1.le]
          exact Icc_subset_Icc_right ht₁.2.le
        · rw [uIcc_of_le ht₀_lt.le] at ht
          simp [γ, ht.2]
    have h2_ac : AbsolutelyContinuousOnInterval γ t₁ b₂ := by
      refine hγ₂.2.1.congr fun t ht ↦ ?_
      rw [uIcc_of_le (by linarith [hγ₂.1] : t₁ ≤ b₂)] at ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht₁_lt
      · simp [γ, hγ₂.2.2.1]
      · simp [γ, not_le.mpr ht₁_lt]
    exact ac_join ht₁.1 hγ₂.1.le h1_ac h2_ac
  refine ⟨γ, ht₀_b₂, h_ac, by simp [γ, ht₁.1, hγ₁.2.2.1], fun t ht ↦ ?_, ?_⟩
  · by_cases hle : t ≤ t₁
    · simpa [γ, hle] using hγ₁.2.2.2.1 t ⟨ht.1, hle.trans ht₁.2.le⟩
    · simpa [γ, hle] using hγ₂.2.2.2.1 t ⟨(not_le.mp hle).le, ht.2⟩
  · have hae1 := (ae_restrict_iff' measurableSet_Icc).mp hγ₁.2.2.2.2
    have hae2 := (ae_restrict_iff' measurableSet_Icc).mp hγ₂.2.2.2.2
    have hne : ∀ᵐ t : ℝ, t ≠ t₁ := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae1, hae2, hne] with t ht1 ht2 hnet ht_mem
    by_cases hlt : t < t₁
    · have hd := ht1 ⟨ht_mem.1, hlt.le.trans ht₁.2.le⟩
      refine (hd.congr_of_eventuallyEq
        (Filter.Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦ by simp [γ, hs.le])).congr_deriv
        (by simp [γ, hlt.le])
    · have hgt : t₁ < t := lt_of_le_of_ne (not_lt.mp hlt) hnet.symm
      have hd := ht2 ⟨hgt.le, ht_mem.2⟩
      refine (hd.congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioi_mem_nhds hgt) fun s hs ↦ by
          simp [γ, not_le.mpr hs])).congr_deriv (by simp [γ, not_le.mpr hgt])

/-- Upper endpoint of the maximal forward Carathéodory existence interval starting at `t₀`. -/
def caraMaxTime (U : Set E) (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) : EReal :=
  ⨆ p : {b : ℝ // ∃ γ, IsLocalCaratheodorySol U f t₀ b x₀ γ}, (p.1 : EReal)

/-- Canonical maximal forward Carathéodory trajectory on `[t₀, caraMaxTime)`. -/
def caraMaxSol (U : Set E) (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (t : ℝ) : E := by
  classical
  exact if h : ∃ p : {b : ℝ // ∃ γ, IsLocalCaratheodorySol U f t₀ b x₀ γ}, t ∈ Icc t₀ p.1
    then h.choose.2.choose t
    else x₀

/-- **Maximal forward Carathéodory continuation and compact escape on open sets**
([coddington1955]). Given `IsLocalCaratheodoryOn U f`, `t₀ : ℝ`, and `x₀ ∈ U`, constructs the
maximal forward existence time `caraMaxTime U f t₀ x₀ > t₀` and canonical trajectory
`caraMaxSol U f t₀ x₀` agreeing with every local Carathéodory solution, which leaves every
compact `K ⊆ U` if `caraMaxTime < ⊤`. -/
@[main_result, cite coddington1955
  "Chapter 2, Theorem 1.3, Maximal forward Carathéodory continuation and compact escape"]
theorem caratheodory_maximal_forward_extension {U : Set E} {f : ℝ → E → E}
    (hf : IsLocalCaratheodoryOn U f) (t₀ : ℝ) {x₀ : E} (hx₀ : x₀ ∈ U) :
    (t₀ : EReal) < caraMaxTime U f t₀ x₀ ∧
    caraMaxSol U f t₀ x₀ t₀ = x₀ ∧
    (∀ b : ℝ, t₀ < b → (b : EReal) < caraMaxTime U f t₀ x₀ →
      IsLocalCaratheodorySol U f t₀ b x₀ (caraMaxSol U f t₀ x₀)) ∧
    (∀ T : ℝ, caraMaxTime U f t₀ x₀ = (T : EReal) →
      ∀ K : Set E, IsCompact K → K ⊆ U → ∀ᶠ t in 𝓝[<] T, caraMaxSol U f t₀ x₀ t ∉ K) := by
  obtain ⟨δ₀, hδ₀, γ₀, hγ₀⟩ := caratheodory_local_existence_on_open hf t₀ hx₀
  have hmax_gt : (t₀ : EReal) < caraMaxTime U f t₀ x₀ :=
    lt_of_lt_of_le (show (t₀ : EReal) < ((t₀ + δ₀ : ℝ) : EReal) from
      EReal.coe_lt_coe_iff.mpr (by linarith))
      (le_iSup (fun q : {b : ℝ // ∃ γ, IsLocalCaratheodorySol U f t₀ b x₀ γ} ↦ (q.1 : EReal))
        ⟨t₀ + δ₀, γ₀, hγ₀⟩)
  have heq_on : ∀ b : ℝ, ∀ γ : ℝ → E, IsLocalCaratheodorySol U f t₀ b x₀ γ →
      EqOn (caraMaxSol U f t₀ x₀) γ (Icc t₀ b) := by
    intro b γ hγ t ht
    classical
    have hex : ∃ p : {b' : ℝ // ∃ γ', IsLocalCaratheodorySol U f t₀ b' x₀ γ'}, t ∈ Icc t₀ p.1 :=
      ⟨⟨b, γ, hγ⟩, ht⟩
    simp only [caraMaxSol, hex, ↓reduceDIte]
    exact eqOn_of_isLocalCaratheodorySol hf hex.choose.2.choose_spec hγ
      ⟨ht.1, le_min hex.choose_spec.2 ht.2⟩
  have hinit : caraMaxSol U f t₀ x₀ t₀ = x₀ := by
    rw [heq_on (t₀ + δ₀) γ₀ hγ₀ ⟨le_rfl, by linarith⟩, hγ₀.2.2.1]
  have hsol_on : ∀ b : ℝ, t₀ < b → (b : EReal) < caraMaxTime U f t₀ x₀ →
      IsLocalCaratheodorySol U f t₀ b x₀ (caraMaxSol U f t₀ x₀) := by
    intro b htb hb_max
    obtain ⟨⟨b', γ', hγ'⟩, hb'⟩ := lt_iSup_iff.mp hb_max
    have hbb' : b < b' := EReal.coe_lt_coe_iff.mp hb'
    have h_eq := heq_on b' γ' hγ'
    refine ⟨htb, ?_, hinit, fun t ht ↦ h_eq ⟨ht.1, ht.2.trans hbb'.le⟩ ▸
        hγ'.2.2.2.1 t ⟨ht.1, ht.2.trans hbb'.le⟩, ?_⟩
    · refine (hγ'.2.1.mono ?_).congr fun t ht ↦ ?_
      · rw [uIcc_of_le htb.le, uIcc_of_le hγ'.1.le]
        exact Icc_subset_Icc_right hbb'.le
      · rw [uIcc_of_le htb.le] at ht
        exact (h_eq ⟨ht.1, ht.2.trans hbb'.le⟩).symm
    · have hae := (ae_restrict_iff' measurableSet_Icc).mp hγ'.2.2.2.2
      have hne_b : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
      have hne_t₀ : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [ae_iff, measure_singleton]
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hae, hne_b, hne_t₀] with t ht hnb hnt₀ ht_mem
      have h_eq_t : caraMaxSol U f t₀ x₀ t = γ' t := h_eq ⟨ht_mem.1, ht_mem.2.trans hbb'.le⟩
      have hd := ht ⟨ht_mem.1, ht_mem.2.trans hbb'.le⟩
      rw [h_eq_t]
      refine hd.congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioo_mem_nhds (ht_mem.1.lt_of_ne' hnt₀)
          (ht_mem.2.lt_of_ne hnb)) fun s hs ↦ h_eq ⟨hs.1.le, hs.2.le.trans hbb'.le⟩)
  refine ⟨hmax_gt, hinit, hsol_on, fun T hT K hK_comp hK_sub ↦ ?_⟩
  have ht₀_T : t₀ < T := by
    have := hmax_gt
    rwa [hT, EReal.coe_lt_coe_iff] at this
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∃ᶠ t in 𝓝[<] T, caraMaxSol U f t₀ x₀ t ∈ K :=
    hnot.mono fun _ ht ↦ not_not.mp ht
  have hseq : ∀ n : ℕ, ∃ t ∈ Ioo (max t₀ (T - (n + 1 : ℝ)⁻¹)) T,
      caraMaxSol U f t₀ x₀ t ∈ K := fun n ↦
    Filter.frequently_iff.mp hfreq (Ioo_mem_nhdsLT
      (max_lt ht₀_T (by linarith [show (0 : ℝ) < (n + 1 : ℝ)⁻¹ by positivity])))
  choose t ht_mem ht_K using hseq
  obtain ⟨xStar, hxStar_K, φ, hφ_mono, hφ_lim⟩ := hK_comp.isSeqCompact (fun n ↦ ht_K n)
  have ht_lim : Tendsto (fun k ↦ t (φ k)) atTop (𝓝 T) :=
    tendsto_subseq_from_freq hφ_mono ht_mem
  obtain ⟨δ, hδ, r, hr, k, m, hsub, hk_int, hk_nn, hm_int, hf_meas, hm_bd, hlip⟩ :=
    hf.exists_local_box (t₀ := T) (hK_sub hxStar_K)
  have hm_uIcc : IntegrableOn m (uIcc (T - δ) (T + δ)) := by
    rwa [uIcc_of_le (by linarith : T - δ ≤ T + δ)]
  have hcont_m : ContinuousOn (fun s ↦ ∫ u in (T - δ)..s, m u) (Icc (T - δ) (T + δ)) := by
    have := intervalIntegral.continuousOn_primitive_interval hm_uIcc
    rwa [uIcc_of_le (by linarith : T - δ ≤ T + δ)] at this
  have hlim_m : Tendsto (fun s ↦ ∫ u in (T - δ)..s, m u) (𝓝[Icc (T - δ) (T + δ)] T)
      (𝓝 (∫ u in (T - δ)..T, m u)) := hcont_m T ⟨by linarith, by linarith⟩
  obtain ⟨η, hη, hη_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hlim_m (Metric.ball_mem_nhds _ (by positivity : 0 < r / 4)))
  let δ₁ := min (δ / 2) (η / 2); have hδ₁ : 0 < δ₁ := by positivity
  obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp ht_lim δ₁ hδ₁
  obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp hφ_lim (r / 2) (by positivity)
  let k₀ := max k₁ k₂; let t₁ := t (φ k₀); let x₁ := caraMaxSol U f t₀ x₀ t₁
  have ht₁_lt_T : t₁ < T := (ht_mem (φ k₀)).2
  have ht₁_gt_t₀ : t₀ < t₁ := (le_max_left _ _).trans_lt (ht_mem (φ k₀)).1
  have hT_t₁ : T - t₁ < δ₁ := by
    have := hk₁ k₀ (le_max_left _ _)
    rwa [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt_T), neg_sub] at this
  have hx₁_ball : dist x₁ xStar < r / 2 := hk₂ k₀ (le_max_right _ _)
  let b₂ := T + δ₁; have ht₁_b₂ : t₁ < b₂ := by linarith [hδ₁]
  have hsub_t12 : Icc t₁ b₂ ⊆ Icc (T - δ) (T + δ) := fun s hs ↦
    ⟨by linarith [hs.1, min_le_left (δ / 2) (η / 2)],
     by linarith [hs.2, min_le_left (δ / 2) (η / 2)]⟩
  have hcar := caratheodory_retract_box hr hk_int hk_nn hm_int hf_meas hm_bd hlip ht₁_b₂.le
    (by linarith [min_le_left (δ / 2) (η / 2)]) (by linarith [min_le_left (δ / 2) (η / 2)])
  let γ₂ := hcar.forwardSol x₁
  have hγ₂_ball : ∀ s ∈ Icc t₁ b₂, γ₂ s ∈ closedBall xStar r := fun s hs ↦ by
    rw [mem_closedBall]
    have h_eq : γ₂ s = x₁ + ∫ u in t₁..s, f u (retractBall xStar r (γ₂ u)) :=
      hcar.forwardSol_eq_add_intervalIntegral x₁ s hs
    have hf_int := (hcar.integrableOn_comp (hcar.continuousOn_forwardSol x₁)).mono_set
      (Icc_subset_Icc_right hs.2)
    have hm_int_1s : IntegrableOn m (Icc t₁ s) :=
      hm_int.mono_set (fun u hu ↦ hsub_t12 ⟨hu.1, hu.2.trans hs.2⟩)
    have hnorm : ‖γ₂ s - x₁‖ ≤ ∫ u in t₁..s, m u := by
      rw [h_eq, add_sub_cancel_left]
      refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
      refine intervalIntegral.integral_mono_ae_restrict hs.1
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr hf_int.norm)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr hm_int_1s) ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hm_bd] with u hu h1s
      exact hu (hsub_t12 ⟨h1s.1, h1s.2.trans hs.2⟩) _ (retractBall_mem_closedBall hr.le)
    have ht₁_in : t₁ ∈ Metric.ball T η ∩ Icc (T - δ) (T + δ) :=
      ⟨Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt_T), neg_sub]
        exact hT_t₁.trans_le ((min_le_right _ _).trans (by linarith))),
       hsub_t12 ⟨le_rfl, ht₁_b₂.le⟩⟩
    have hs_in : s ∈ Metric.ball T η ∩ Icc (T - δ) (T + δ) :=
      ⟨Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1, hT_t₁, min_le_right (δ / 2) (η / 2)],
               by linarith [hs.2, min_le_right (δ / 2) (η / 2)]⟩),
       hsub_t12 hs⟩
    have hdiff_lt : ∫ u in t₁..s, m u < r / 2 := by
      have ha1 := (intervalIntegrable_iff_integrableOn_Icc_of_le
        (hsub_t12 ⟨le_rfl, ht₁_b₂.le⟩).1).mpr
        (hm_int.mono_set (Icc_subset_Icc_right (hsub_t12 ⟨le_rfl, ht₁_b₂.le⟩).2))
      have ha2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr hm_int_1s
      have h1d := Real.dist_eq _ _ ▸ Metric.mem_ball.mp (hη_ball ht₁_in)
      have h2d := Real.dist_eq _ _ ▸ Metric.mem_ball.mp (hη_ball hs_in)
      linarith [intervalIntegral.integral_add_adjacent_intervals ha1 ha2,
        (abs_lt.mp h1d).1, (abs_lt.mp h2d).2]
    calc dist (γ₂ s) xStar ≤ dist (γ₂ s) x₁ + dist x₁ xStar := dist_triangle _ _ _
      _ = ‖γ₂ s - x₁‖ + dist x₁ xStar := by rw [dist_eq_norm]
      _ ≤ (∫ u in t₁..s, m u) + dist x₁ xStar := add_le_add hnorm le_rfl
      _ ≤ r / 2 + r / 2 := add_le_add hdiff_lt.le hx₁_ball.le
      _ = r := by ring
  have hγ₂_sol : IsLocalCaratheodorySol U f t₁ b₂ x₁ γ₂ := by
    refine ⟨ht₁_b₂, hcar.absolutelyContinuousOnInterval_forwardSol x₁, hcar.forwardSol_initial x₁,
      fun s hs ↦ hsub (hγ₂_ball s hs), ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    exact ((ae_restrict_iff' measurableSet_Icc).mp
      (hcar.forwardSol_ae_hasDerivAt x₁)).mono fun s hs h ↦ by
        have hd := hs h; rwa [retractBall_of_mem (hγ₂_ball s h)] at hd
  let b₁ := (t₁ + T) / 2
  have hsol₁ : IsLocalCaratheodorySol U f t₀ b₁ x₀ (caraMaxSol U f t₀ x₀) :=
    hsol_on b₁ (by dsimp only [b₁]; linarith)
      (by rw [hT, EReal.coe_lt_coe_iff]; dsimp only [b₁]; linarith)
  obtain ⟨γ_ext, hγ_ext⟩ := glue_caratheodory_right hf hsol₁ hγ₂_sol
    ⟨ht₁_gt_t₀.le, by dsimp only [b₁]; linarith⟩ (by dsimp only [b₁]; linarith [hδ₁])
  have hle : (b₂ : EReal) ≤ caraMaxTime U f t₀ x₀ := le_iSup
    (fun q : {b : ℝ // ∃ γ, IsLocalCaratheodorySol U f t₀ b x₀ γ} ↦ (q.1 : EReal))
    ⟨b₂, γ_ext, hγ_ext⟩
  rw [hT, EReal.coe_le_coe_iff] at hle; linarith
end LocalCaratheodory
end ODE

