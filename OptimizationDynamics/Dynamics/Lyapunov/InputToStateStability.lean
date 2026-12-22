/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Lyapunov.StabilityHierarchy
public import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Foundations.Analysis.ODE.Nagumo
import OptimizationDynamics.Meta.Provenance

/-!
# Nonlinear nonadditive input-to-state stability (`3.14`)

Formalizes nonlinear nonadditive input-to-state stability (ISS) Lyapunov theory (`[sontag1989]`,
`[sontag1995]`):
1. Input supremum bound `InputSupBound` and general `InputToStateStable` predicate with
   comparison functions `ClassKL` and `ClassK`.
2. Explicit Sontag decay construction `dissipationKL` (`(w ↦ w + t * ρ w)⁻¹`),
   `issDecayKL`, and `issGainK` for arbitrary `ClassKInf α₁, α₂` and `ClassK α₃, γ_u`.
3. `iss_of_lyapunov_dini`: general nonlinear nonadditive ISS Lyapunov bound for continuous
   trajectories under Dini orbital dissipation (`[sontag1989]`).
4. `iss_asymptotic_gain_of_lyapunov_dini`: asymptotic gain / ultimate boundedness under
   eventually bounded disturbances (`[sontag1989]`).
5. `caratheodory_nonadditive_iss`: end-to-end ISS bound for `L¹`-Carathéodory ODE solutions
   `ODE.IsCaratheodoryLipschitzOn.forwardSol` driven by bounded measurable controls
   (allowing jump discontinuities) (`[sontag1995]`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace OptimizationDynamics

section ISSDefinitions

variable {E U : Type*} [NormedAddCommGroup E] [NormedAddCommGroup U]

/-- Uniform supremum bound `‖u t‖ ≤ M` on `[0, ∞)` for a control/disturbance input `u`. -/
def InputSupBound (u : ℝ → U) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ t ≥ 0, ‖u t‖ ≤ M

/-- Nonlinear input-to-state stability (ISS) for a controlled trajectory operator
`traj : E → (ℝ → U) → ℝ → E`: there exist `β ∈ KL` and `γ ∈ K` such that
`‖traj x₀ u t‖ ≤ β ‖x₀‖ t + γ M` for all `x₀`, `u` bounded by `M ≥ 0`, and `t ≥ 0`. -/
def InputToStateStable (traj : E → (ℝ → U) → ℝ → E) : Prop :=
  ∃ β : ℝ → ℝ → ℝ, ∃ γ : ℝ → ℝ, ClassKL β ∧ ClassK γ ∧
    ∀ x₀ u M, InputSupBound u M → ∀ t ≥ 0, ‖traj x₀ u t‖ ≤ β ‖x₀‖ t + γ M

end ISSDefinitions

section ComparisonKL

/-- Auxiliary `ClassKInf` map `w ↦ w + t * ρ w` used to invert arbitrary `ClassK` decay rates
without assuming global Lipschitzness or solving an auxiliary scalar ODE. -/
def dissipationStep (ρ : ℝ → ℝ) (t w : ℝ) : ℝ :=
  w + t * ρ w

lemma dissipationStep_classKInf {ρ : ℝ → ℝ} (hρ : ClassK ρ) {t : ℝ} (ht : 0 ≤ t) :
    ClassKInf (dissipationStep ρ t) where
  continuousOn := continuousOn_id.add (continuousOn_const.mul hρ.continuousOn)
  zero := by simp [dissipationStep, hρ.zero]
  strictMonoOn := fun x hx y hy hxy ↦ by
    dsimp only [dissipationStep]
    have hρ_le : ρ x ≤ ρ y := (hρ.le_iff hx hy).mpr hxy.le
    linarith [mul_le_mul_of_nonneg_left hρ_le ht]
  tendsto_atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨max M 0, fun w hw ↦ ?_⟩
    dsimp only [dissipationStep]
    have hw0 : 0 ≤ w := (le_max_right M 0).trans hw
    linarith [le_max_left M 0, mul_nonneg ht (hρ.nonneg hw0)]

/-- Explicit `ClassKL` comparison function induced by an arbitrary `ClassK` dissipation rate `ρ`:
`dissipationKL ρ r t := (w ↦ w + t * ρ w)⁻¹(r)`. -/
noncomputable def dissipationKL (ρ : ℝ → ℝ) (r t : ℝ) : ℝ :=
  ClassKInf.inv (dissipationStep ρ t) r

lemma dissipationKL_classKL {ρ : ℝ → ℝ} (hρ : ClassK ρ) : ClassKL (dissipationKL ρ) where
  classK t ht := (dissipationStep_classKInf hρ ht).inv_classKInf.toClassK
  antitone r hr t₁ ht₁ t₂ ht₂ h₁₂ := by
    have hF₁ := dissipationStep_classKInf hρ ht₁
    have hF₂ := dissipationStep_classKInf hρ ht₂
    set w := dissipationKL ρ r t₂
    have hw0 : 0 ≤ w := hF₂.inv_nonneg hr
    have h1 : dissipationStep ρ t₁ w ≤ dissipationStep ρ t₂ w := by
      dsimp only [dissipationStep]
      linarith [mul_le_mul_of_nonneg_right h₁₂ (hρ.nonneg hw0)]
    have h2 : dissipationStep ρ t₂ w = r := by dsimp only [w, dissipationKL]; exact hF₂.apply_inv hr
    have h3 : dissipationStep ρ t₁ (dissipationKL ρ r t₁) = r := by
      dsimp only [dissipationKL]; exact hF₁.apply_inv hr
    have h_inv_le : w ≤ dissipationKL ρ r t₁ := by
      dsimp only [dissipationKL] at h3 ⊢
      exact (hF₁.le_iff hw0 (hF₁.inv_nonneg hr)).mp (by linarith)
    exact h_inv_le
  tendsto_zero r hr := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · refine ⟨0, fun t ht ↦ ?_⟩
      have hF := dissipationStep_classKInf hρ ht
      rw [dissipationKL, hF.inv_classKInf.zero, Real.dist_eq, sub_zero, abs_zero]
      exact hε
    · have hρe : 0 < ρ ε := hρ.pos hε
      refine ⟨max 0 (r / ρ ε), fun t ht ↦ ?_⟩
      have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
      have ht_ge : r / ρ ε ≤ t := (le_max_right _ _).trans ht
      have hF := dissipationStep_classKInf hρ ht0
      have h_mul : r ≤ t * ρ ε := by
        have := mul_le_mul_of_nonneg_right ht_ge hρe.le
        rwa [div_mul_cancel₀ _ hρe.ne'] at this
      have h_lt : dissipationStep ρ t (dissipationKL ρ r t) < dissipationStep ρ t ε := by
        dsimp only [dissipationKL]
        rw [hF.apply_inv hr]
        dsimp only [dissipationStep]
        linarith
      have h_w_lt : dissipationKL ρ r t < ε :=
        (hF.lt_iff (hF.inv_nonneg hr) hε.le).mp h_lt
      have h_nn : 0 ≤ dissipationKL ρ r t := by dsimp only [dissipationKL]; exact hF.inv_nonneg hr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h_nn]
      exact h_w_lt

/-- Explicit `ClassKL` decay bound for state norm from ISS Lyapunov data `(α₁, α₂, α₃)`. -/
noncomputable def issDecayKL (α₁ α₂ α₃ : ℝ → ℝ) (r t : ℝ) : ℝ :=
  ClassKInf.inv α₁ (dissipationKL (fun w ↦ α₃ (ClassKInf.inv α₂ w)) (α₂ r) t)

lemma issDecayKL_classKL {α₁ α₂ α₃ : ℝ → ℝ} (hα₁ : ClassKInf α₁) (hα₂ : ClassKInf α₂)
    (hα₃ : ClassK α₃) : ClassKL (issDecayKL α₁ α₂ α₃) := by
  have hρ : ClassK (fun w ↦ α₃ (ClassKInf.inv α₂ w)) := hα₃.comp hα₂.inv_classKInf.toClassK
  have hβV : ClassKL (dissipationKL (fun w ↦ α₃ (ClassKInf.inv α₂ w))) := dissipationKL_classKL hρ
  refine ⟨fun t ht ↦ (hα₁.inv_classKInf.toClassK.comp (hβV.classK t ht)).comp hα₂.toClassK,
    fun r hr t₁ ht₁ t₂ ht₂ h₁₂ ↦ ?_, fun r hr ↦ ?_⟩
  · have h_le := hβV.antitone (α₂ r) (hα₂.nonneg hr) ht₁ ht₂ h₁₂
    exact (hα₁.inv_classKInf.le_iff
      (hβV.nonneg (hα₂.nonneg hr) ht₂) (hβV.nonneg (hα₂.nonneg hr) ht₁)).mpr h_le
  · have h_tend := hβV.tendsto_zero (α₂ r) (hα₂.nonneg hr)
    have h_cont : ContinuousWithinAt (ClassKInf.inv α₁) (Ici 0) 0 :=
      hα₁.inv_classKInf.continuousOn 0 le_rfl
    have h_mem : Tendsto (fun t ↦ dissipationKL (fun w ↦ α₃ (ClassKInf.inv α₂ w)) (α₂ r) t)
        atTop (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_tend
        (eventually_atTop.mpr ⟨0, fun t ht ↦ hβV.nonneg (hα₂.nonneg hr) ht⟩)
    simpa [issDecayKL, Function.comp_def, hα₁.inv_classKInf.zero] using h_cont.tendsto.comp h_mem

/-- Explicit `ClassK` asymptotic gain function from ISS Lyapunov data `(α₁, α₂, γ_u)`. -/
noncomputable def issGainK (α₁ α₂ γ_u : ℝ → ℝ) (s : ℝ) : ℝ :=
  ClassKInf.inv α₁ (α₂ (γ_u s))

lemma issGainK_classK {α₁ α₂ γ_u : ℝ → ℝ} (hα₁ : ClassKInf α₁) (hα₂ : ClassKInf α₂)
    (hγu : ClassK γ_u) : ClassK (issGainK α₁ α₂ γ_u) :=
  (hα₁.inv_classKInf.toClassK.comp hα₂.toClassK).comp hγu

end ComparisonKL

section ScalarDiniISS

private lemma scalar_dini_nonpos_on_Icc {g : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b))
    (hdini : ∀ s ∈ Ico a b, ∀ ε > 0, ∀ δ > 0, ∃ h ∈ Ioo 0 δ, g (s + h) ≤ g s + ε * h) :
    ∀ t ∈ Icc a b, g t ≤ g a := by
  let g₀ : ℝ → ℝ := fun u ↦ g (a + u)
  have hg₀_cont : ContinuousOn g₀ (Icc 0 (b - a)) :=
    hg.comp (continuousOn_const.add continuousOn_id) fun u hu ↦
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hg₀_dini : ∀ u ∈ Ico 0 (b - a), ∀ ε > 0, ∀ δ > 0,
      ∃ h ∈ Ioo 0 δ, g₀ (u + h) ≤ g₀ u + ε * h := by
    intro u hu ε hε δ hδ
    obtain ⟨h, hh, hstep⟩ := hdini (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩ ε hε δ hδ
    refine ⟨h, hh, ?_⟩
    simpa [g₀, add_assoc] using hstep
  intro t ht
  have hle := ODE.le_of_lower_dini_nonpos hg₀_cont hg₀_dini (t - a)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa [g₀] using hle

/-- If a nonnegative continuous scalar function satisfies `D⁺ v(s) ≤ -ρ(v s)` whenever `c ≤ v s`
on `[0, t)`, then `v t ≤ max (dissipationKL ρ (v 0) t) c`. -/
lemma scalar_dini_iss_bound {v ρ : ℝ → ℝ} {t c : ℝ} (ht : 0 ≤ t) (_hc : 0 ≤ c) (hρ : ClassK ρ)
    (hv_cont : ContinuousOn v (Icc 0 t)) (hv_nn : ∀ s ∈ Icc 0 t, 0 ≤ v s)
    (hdini : ∀ s ∈ Ico 0 t, c ≤ v s → ∀ ε > 0, ∀ δ > 0,
      ∃ h ∈ Ioo 0 δ, v (s + h) - v s ≤ (-ρ (v s) + ε) * h) :
    v t ≤ max (dissipationKL ρ (v 0) t) c := by
  by_cases hvc : v t ≤ c
  · exact hvc.trans (le_max_right _ _)
  · push Not at hvc
    have h_gt_all : ∀ s ∈ Icc 0 t, c < v s := by
      by_contra hnot
      push Not at hnot
      let S : Set ℝ := {s ∈ Icc 0 t | v s ≤ c}
      have hS_ne : S.Nonempty := by
        obtain ⟨s, hs, hvs⟩ := hnot
        exact ⟨s, hs, hvs⟩
      have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
      have hS_cl : IsClosed S := by
        have hpre : S = Icc 0 t ∩ v ⁻¹' Iic c := by ext s; simp [S]
        rw [hpre]
        exact hv_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      let t₀ := sSup S
      have ht₀_mem : t₀ ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
      have ht₀_lt : t₀ < t := by
        refine lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ ?_
        linarith [heq ▸ ht₀_mem.2]
      have h_ge_after : ∀ s ∈ Icc t₀ t, c ≤ v s := by
        intro s hs
        rcases eq_or_lt_of_le hs.1 with rfl | hlt
        · by_contra hlt_c
          push Not at hlt_c
          have h_cont_at : ContinuousWithinAt v (Icc 0 t) t₀ := hv_cont t₀ ht₀_mem.1
          obtain ⟨δ, hδ, hδ_v⟩ := Metric.continuousWithinAt_iff.mp h_cont_at (c - v t₀)
            (sub_pos.mpr hlt_c)
          let s₁ := t₀ + min (δ / 2) ((t - t₀) / 2)
          have hs₁_gt : t₀ < s₁ := by
            dsimp only [s₁]
            linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr ht₀_lt))]
          have hs₁_le : s₁ ≤ t := by
            dsimp only [s₁]
            linarith [min_le_right (δ / 2) ((t - t₀) / 2)]
          have hs₁_dist : dist s₁ t₀ < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs₁_gt)]
            dsimp only [s₁]
            linarith [min_le_left (δ / 2) ((t - t₀) / 2)]
          have hvs₁ := hδ_v ⟨ht₀_mem.1.1.trans hs₁_gt.le, hs₁_le⟩ hs₁_dist
          rw [Real.dist_eq, abs_lt] at hvs₁
          have hs₁_mem : s₁ ∈ S := ⟨⟨ht₀_mem.1.1.trans hs₁_gt.le, hs₁_le⟩, by linarith [hvs₁.2]⟩
          exact not_lt.mpr (le_csSup hS_bdd hs₁_mem) hs₁_gt
        · by_contra hlt_c
          push Not at hlt_c
          have hs_mem : s ∈ S := ⟨⟨ht₀_mem.1.1.trans hlt.le, hs.2⟩, hlt_c.le⟩
          exact not_lt.mpr (le_csSup hS_bdd hs_mem) hlt
      have hle_t : v t ≤ v t₀ :=
        scalar_dini_nonpos_on_Icc ht₀_lt.le (hv_cont.mono (Icc_subset_Icc_left ht₀_mem.1.1))
          (fun s hs ε hε δ hδ ↦ by
            have hs_ge : c ≤ v s := h_ge_after s ⟨hs.1, hs.2.le⟩
            obtain ⟨h, hh, hstep⟩ := hdini s ⟨ht₀_mem.1.1.trans hs.1, hs.2⟩ hs_ge ε hε δ hδ
            have hρ_nn : 0 ≤ ρ (v s) := hρ.nonneg (hv_nn s ⟨ht₀_mem.1.1.trans hs.1, hs.2.le⟩)
            exact ⟨h, hh, by nlinarith [hh.1, hρ_nn]⟩)
          t ⟨ht₀_lt.le, le_rfl⟩
      linarith [ht₀_mem.2]
    have h_antitone : ∀ s ∈ Icc 0 t, v t ≤ v s := fun s hs ↦
      scalar_dini_nonpos_on_Icc hs.2 (hv_cont.mono (Icc_subset_Icc_left hs.1))
        (fun u hu ε hε δ hδ ↦ by
          have hu_mem : u ∈ Icc 0 t := ⟨hs.1.trans hu.1, hu.2.le⟩
          obtain ⟨h, hh, hstep⟩ := hdini u ⟨hs.1.trans hu.1, hu.2⟩ (h_gt_all u hu_mem).le ε hε δ hδ
          have hρ_nn : 0 ≤ ρ (v u) := hρ.nonneg (hv_nn u hu_mem)
          exact ⟨h, hh, by nlinarith [hh.1, hρ_nn]⟩)
        t ⟨hs.2, le_rfl⟩
    let w := v t
    have hw0 : 0 ≤ w := hv_nn t ⟨ht, le_rfl⟩
    let g : ℝ → ℝ := fun s ↦ v s + s * ρ w
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      hv_cont.add (continuousOn_id.mul continuousOn_const)
    have hg_dini : ∀ s ∈ Ico 0 t, ∀ ε > 0, ∀ δ > 0,
        ∃ h ∈ Ioo 0 δ, g (s + h) ≤ g s + ε * h := by
      intro s hs ε hε δ hδ
      have hs_mem : s ∈ Icc 0 t := ⟨hs.1, hs.2.le⟩
      obtain ⟨h, hh, hstep⟩ := hdini s hs (h_gt_all s hs_mem).le ε hε δ hδ
      have hρ_ge : ρ w ≤ ρ (v s) := (hρ.le_iff hw0 (hv_nn s hs_mem)).mpr (h_antitone s hs_mem)
      refine ⟨h, hh, ?_⟩
      dsimp only [g]
      nlinarith [hh.1, hρ_ge]
    have hle := ODE.le_of_lower_dini_nonpos hg_cont hg_dini t ⟨ht, le_rfl⟩
    have hF_le : dissipationStep ρ t w ≤ v 0 := by
      dsimp only [g, dissipationStep] at hle ⊢
      linarith
    have hF := dissipationStep_classKInf hρ ht
    have h_v0_nn : 0 ≤ v 0 := hv_nn 0 ⟨le_rfl, ht⟩
    have h_eq : dissipationStep ρ t (dissipationKL ρ (v 0) t) = v 0 := by
      dsimp only [dissipationKL]; exact hF.apply_inv h_v0_nn
    have hw_le : w ≤ dissipationKL ρ (v 0) t := by
      dsimp only [dissipationKL] at h_eq ⊢
      exact (hF.le_iff hw0 (hF.inv_nonneg h_v0_nn)).mp (by linarith)
    exact hw_le.trans (le_max_left _ _)

/-- Same ISS comparison bound for an absolutely continuous scalar function whose derivative
satisfies `deriv v s ≤ -ρ (v s)` almost everywhere whenever `c ≤ v s`. -/
lemma scalar_ac_iss_bound {v ρ : ℝ → ℝ} {T t c : ℝ} (ht : t ∈ Icc 0 T) (_hc : 0 ≤ c) (hρ : ClassK ρ)
    (hv_ac : AbsolutelyContinuousOnInterval v 0 T) (hv_nn : ∀ s ∈ Icc 0 T, 0 ≤ v s)
    (hderiv : ∀ᵐ s ∂volume.restrict (Icc 0 T), c ≤ v s → deriv v s ≤ -ρ (v s)) :
    v t ≤ max (dissipationKL ρ (v 0) t) c := by
  have hv_cont : ContinuousOn v (Icc 0 T) := uIcc_of_le (ht.1.trans ht.2) ▸ hv_ac.continuousOn
  have hsub_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      (∀ s ∈ Icc a b, c ≤ v s) →
      v b - v a ≤ -(b - a) * ρ (v b) ∨ False := fun a b ha hab hbT hge ↦ by
    left
    have hac_ab : AbsolutelyContinuousOnInterval v a b :=
      hv_ac.mono (by rw [uIcc_of_le hab, uIcc_of_le (ht.1.trans ht.2)]; exact Icc_subset_Icc ha hbT)
    have hmono : ∀ s ∈ Icc a b, v b ≤ v s := fun s hs ↦ by
      have hac_sb : AbsolutelyContinuousOnInterval v s b :=
        hac_ab.mono (by rw [uIcc_of_le hs.2, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 le_rfl)
      have hftc := hac_sb.integral_deriv_eq_sub
      have h_ae_le : ∀ᵐ u ∂volume.restrict (Ioc s b), deriv v u ≤ 0 := by
        have hsub : Ioc s b ⊆ Icc 0 T := fun u hu ↦ ⟨ha.trans (hs.1.trans hu.1.le), hu.2.trans hbT⟩
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hderiv,
          ae_restrict_mem measurableSet_Ioc] with u hu hu_mem
        have hu_ge : c ≤ v u := hge u ⟨hs.1.trans hu_mem.1.le, hu_mem.2⟩
        have hρ_nn : 0 ≤ ρ (v u) := hρ.nonneg (hv_nn u (hsub hu_mem))
        linarith [hu hu_ge]
      have h_int_le : ∫ u in s..b, deriv v u ≤ ∫ u in s..b, (0 : ℝ) := by
        rw [intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_of_le hs.2]
        exact MeasureTheory.integral_mono_ae
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2).mp hac_sb.intervalIntegrable_deriv)
          (integrableOn_zero) h_ae_le
      rw [hftc, intervalIntegral.integral_zero] at h_int_le
      linarith
    have hftc := hac_ab.integral_deriv_eq_sub
    have h_ae_le : ∀ᵐ u ∂volume.restrict (Ioc a b), deriv v u ≤ -ρ (v b) := by
      have hsub : Ioc a b ⊆ Icc 0 T := fun u hu ↦ ⟨ha.trans hu.1.le, hu.2.trans hbT⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hderiv,
        ae_restrict_mem measurableSet_Ioc] with u hu hu_mem
      have hu_ab : u ∈ Icc a b := ⟨hu_mem.1.le, hu_mem.2⟩
      have hρ_ge : ρ (v b) ≤ ρ (v u) :=
        (hρ.le_iff (hv_nn b ⟨ha.trans hab, hbT⟩) (hv_nn u (hsub hu_mem))).mpr (hmono u hu_ab)
      linarith [hu (hge u hu_ab)]
    have h_int_le : ∫ u in a..b, deriv v u ≤ ∫ u in a..b, (-ρ (v b)) := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact MeasureTheory.integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hac_ab.intervalIntegrable_deriv)
        (continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self) h_ae_le
    rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at h_int_le
    linarith
  by_cases hvc : v t ≤ c
  · exact hvc.trans (le_max_right _ _)
  · push Not at hvc
    have h_gt_all : ∀ s ∈ Icc 0 t, c < v s := by
      by_contra hnot
      push Not at hnot
      let S : Set ℝ := {s ∈ Icc 0 t | v s ≤ c}
      have hS_ne : S.Nonempty := by obtain ⟨s, hs, hvs⟩ := hnot; exact ⟨s, hs, hvs⟩
      have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
      have hS_cl : IsClosed S := by
        have hpre : S = Icc 0 t ∩ v ⁻¹' Iic c := by ext s; simp [S]
        rw [hpre]
        exact (hv_cont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic
      let t₀ := sSup S
      have ht₀_mem : t₀ ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
      have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by linarith [heq ▸ ht₀_mem.2]
      have h_ge_after : ∀ s ∈ Icc t₀ t, c ≤ v s := by
        intro s hs
        rcases eq_or_lt_of_le hs.1 with rfl | hlt
        · by_contra hlt_c
          push Not at hlt_c
          have h_cont_at : ContinuousWithinAt v (Icc 0 t) t₀ :=
            (hv_cont.mono (Icc_subset_Icc_right ht.2)) t₀ ht₀_mem.1
          obtain ⟨δ, hδ, hδ_v⟩ := Metric.continuousWithinAt_iff.mp h_cont_at (c - v t₀)
            (sub_pos.mpr hlt_c)
          let s₁ := t₀ + min (δ / 2) ((t - t₀) / 2)
          have hs₁_gt : t₀ < s₁ := by
            dsimp only [s₁]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr ht₀_lt))]
          have hs₁_le : s₁ ≤ t := by
            dsimp only [s₁]; linarith [min_le_right (δ / 2) ((t - t₀) / 2)]
          have hs₁_dist : dist s₁ t₀ < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs₁_gt)]
            dsimp only [s₁]; linarith [min_le_left (δ / 2) ((t - t₀) / 2)]
          have hvs₁ := hδ_v ⟨ht₀_mem.1.1.trans hs₁_gt.le, hs₁_le⟩ hs₁_dist
          rw [Real.dist_eq, abs_lt] at hvs₁
          have hs₁_mem : s₁ ∈ S := ⟨⟨ht₀_mem.1.1.trans hs₁_gt.le, hs₁_le⟩, by linarith [hvs₁.2]⟩
          exact not_lt.mpr (le_csSup hS_bdd hs₁_mem) hs₁_gt
        · by_contra hlt_c
          push Not at hlt_c
          exact not_lt.mpr (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans hlt.le, hs.2⟩, hlt_c.le⟩) hlt
      rcases hsub_int t₀ t ht₀_mem.1.1 ht₀_lt.le ht.2 h_ge_after with hle | hf
      · have hρ_nn : 0 ≤ ρ (v t) := hρ.nonneg (hv_nn t ht)
        have : 0 ≤ (t - t₀) * ρ (v t) := mul_nonneg (sub_nonneg.mpr ht₀_lt.le) hρ_nn
        linarith [ht₀_mem.2]
      · exact hf.elim
    rcases hsub_int 0 t le_rfl ht.1 ht.2 (fun s hs ↦ (h_gt_all s hs).le) with hle | hf
    · have hF_le : dissipationStep ρ t (v t) ≤ v 0 := by
        dsimp only [dissipationStep]; linarith
      have hF := dissipationStep_classKInf hρ ht.1
      have h_v0_nn : 0 ≤ v 0 := hv_nn 0 ⟨le_rfl, ht.1.trans ht.2⟩
      have h_eq : dissipationStep ρ t (dissipationKL ρ (v 0) t) = v 0 := by
        dsimp only [dissipationKL]; exact hF.apply_inv h_v0_nn
      have hw_le : v t ≤ dissipationKL ρ (v 0) t := by
        dsimp only [dissipationKL] at h_eq ⊢
        exact (hF.le_iff (hv_nn t ht) (hF.inv_nonneg h_v0_nn)).mp (by linarith)
      exact hw_le.trans (le_max_left _ _)
    · exact hf.elim

end ScalarDiniISS

section MainISS

variable {E U : Type*} [NormedAddCommGroup E] [NormedAddCommGroup U]

/-- **Nonlinear nonadditive ISS Lyapunov bound (Dini form)** ([sontag1989]).
Let `V : E → ℝ` be continuous and radially unbounded (`α₁ ‖y‖ ≤ V y ≤ α₂ ‖y‖` with
`α₁, α₂ ∈ K_∞`), and let `α₃, γ_u ∈ K`. With `β := issDecayKL α₁ α₂ α₃` (`ClassKL β`) and
`γ := issGainK α₁ α₂ γ_u` (`ClassK γ`) depending only on `(α₁, α₂, α₃, γ_u)`, every continuous
trajectory `x : ℝ → E` with bounded input `u : ℝ → U` (`‖u t‖ ≤ M` for `t ≥ 0`) satisfying the
lower-Dini ISS Lyapunov dissipation
`γ_u ‖u t‖ ≤ ‖x t‖ → D⁺ (V ∘ x)(t) ≤ -α₃ ‖x t‖` obeys
`‖x t‖ ≤ max (β ‖x 0‖ t) (γ M) ≤ β ‖x 0‖ t + γ M` for all `t ≥ 0`. -/
@[main_result, cite sontag1989
  "Sontag (1989), ISS Lyapunov characterization with nonlinear K_inf/KL comparison functions"]
theorem iss_of_lyapunov_dini {V : E → ℝ} {α₁ α₂ α₃ γ_u : ℝ → ℝ}
    (hα₁ : ClassKInf α₁) (hα₂ : ClassKInf α₂) (hα₃ : ClassK α₃) (hγu : ClassK γ_u)
    (hVc : Continuous V) (hVbd : ∀ y : E, α₁ ‖y‖ ≤ V y ∧ V y ≤ α₂ ‖y‖) :
    let β := issDecayKL α₁ α₂ α₃
    let γ := issGainK α₁ α₂ γ_u
    ClassKL β ∧ ClassK γ ∧
      ∀ (x : ℝ → E) (u : ℝ → U) (M : ℝ),
        ContinuousOn x (Ici 0) → InputSupBound u M →
        (∀ t ≥ 0, γ_u ‖u t‖ ≤ ‖x t‖ → ∀ ε > 0, ∀ δ > 0,
          ∃ h ∈ Ioo 0 δ, V (x (t + h)) - V (x t) ≤ (-α₃ ‖x t‖ + ε) * h) →
        ∀ t ≥ 0, ‖x t‖ ≤ max (β ‖x 0‖ t) (γ M) ∧ ‖x t‖ ≤ β ‖x 0‖ t + γ M := by
  intro β γ
  have hβ : ClassKL β := issDecayKL_classKL hα₁ hα₂ hα₃
  have hγ : ClassK γ := issGainK_classK hα₁ hα₂ hγu
  refine ⟨hβ, hγ, fun x u M hx_cont hu hdiss t ht ↦ ?_⟩
  let ρ : ℝ → ℝ := fun w ↦ α₃ (ClassKInf.inv α₂ w)
  have hρ : ClassK ρ := hα₃.comp hα₂.inv_classKInf.toClassK
  let c : ℝ := α₂ (γ_u M)
  have hc : 0 ≤ c := hα₂.nonneg (hγu.nonneg hu.1)
  have hv_cont : ContinuousOn (fun s ↦ V (x s)) (Icc 0 t) :=
    hVc.comp_continuousOn (hx_cont.mono fun _ hs ↦ hs.1)
  have hv_nn : ∀ s ∈ Icc 0 t, 0 ≤ V (x s) := fun s _ ↦
    (hα₁.nonneg (norm_nonneg _)).trans (hVbd (x s)).1
  have hv_dini : ∀ s ∈ Ico 0 t, c ≤ V (x s) → ∀ ε > 0, ∀ δ > 0,
      ∃ h ∈ Ioo 0 δ, V (x (s + h)) - V (x s) ≤ (-ρ (V (x s)) + ε) * h := by
    intro s hs hVs ε hε δ hδ
    have hα₂_ge : α₂ (γ_u M) ≤ α₂ ‖x s‖ := hVs.trans (hVbd (x s)).2
    have hx_ge_M : γ_u M ≤ ‖x s‖ :=
      (hα₂.le_iff (hγu.nonneg hu.1) (norm_nonneg _)).mp hα₂_ge
    have hγu_le : γ_u ‖u s‖ ≤ γ_u M :=
      (hγu.le_iff (norm_nonneg _) hu.1).mpr (hu.2 s hs.1)
    obtain ⟨h, hh, hstep⟩ := hdiss s hs.1 (hγu_le.trans hx_ge_M) ε hε δ hδ
    have hinv_le : ClassKInf.inv α₂ (V (x s)) ≤ ‖x s‖ := by
      have h1 := (hα₂.inv_classKInf.le_iff (hv_nn s ⟨hs.1, hs.2.le⟩)
        (hα₂.nonneg (norm_nonneg _))).mpr (hVbd (x s)).2
      rwa [hα₂.inv_apply (norm_nonneg _)] at h1
    have hρ_le : ρ (V (x s)) ≤ α₃ ‖x s‖ :=
      (hα₃.le_iff (hα₂.inv_nonneg (hv_nn s ⟨hs.1, hs.2.le⟩)) (norm_nonneg _)).mpr hinv_le
    exact ⟨h, hh, hstep.trans (by nlinarith [hh.1, hρ_le])⟩
  have hV_iss : V (x t) ≤ max (dissipationKL ρ (V (x 0)) t) c :=
    scalar_dini_iss_bound ht hc hρ hv_cont hv_nn hv_dini
  have hV0_le : V (x 0) ≤ α₂ ‖x 0‖ := (hVbd (x 0)).2
  have hKL_mono : dissipationKL ρ (V (x 0)) t ≤ dissipationKL ρ (α₂ ‖x 0‖) t :=
    ((dissipationKL_classKL hρ).classK t ht).le_iff
      (hv_nn 0 ⟨le_rfl, ht⟩) (hα₂.nonneg (norm_nonneg _)) |>.mpr hV0_le
  have hV_le : V (x t) ≤ max (dissipationKL ρ (α₂ ‖x 0‖) t) c :=
    hV_iss.trans (max_le_max hKL_mono le_rfl)
  have h_inv_max : ClassKInf.inv α₁ (max (dissipationKL ρ (α₂ ‖x 0‖) t) c) =
      max (β ‖x 0‖ t) (γ M) := by
    rcases le_total (dissipationKL ρ (α₂ ‖x 0‖) t) c with hle | hle
    · have h_rhs : β ‖x 0‖ t ≤ γ M := (hα₁.inv_classKInf.le_iff
        ((dissipationKL_classKL hρ).nonneg (hα₂.nonneg (norm_nonneg _)) ht) hc).mpr hle
      rw [max_eq_right hle, max_eq_right h_rhs]; rfl
    · have h_rhs : γ M ≤ β ‖x 0‖ t := (hα₁.inv_classKInf.le_iff hc
        ((dissipationKL_classKL hρ).nonneg (hα₂.nonneg (norm_nonneg _)) ht)).mpr hle
      rw [max_eq_left hle, max_eq_left h_rhs]; rfl
  have h_norm_max : ‖x t‖ ≤ max (β ‖x 0‖ t) (γ M) := by
    have h1 : ClassKInf.inv α₁ (V (x t)) ≤
        ClassKInf.inv α₁ (max (dissipationKL ρ (α₂ ‖x 0‖) t) c) :=
      (hα₁.inv_classKInf.le_iff (hv_nn t ⟨ht, le_rfl⟩) (le_max_of_le_right hc)).mpr hV_le
    have h2 : ‖x t‖ ≤ ClassKInf.inv α₁ (V (x t)) := by
      have := (hα₁.inv_classKInf.le_iff (hα₁.nonneg (norm_nonneg _)) (hv_nn t ⟨ht, le_rfl⟩)).mpr
        (hVbd (x t)).1
      rwa [hα₁.inv_apply (norm_nonneg _)] at this
    exact (h2.trans h1).trans_eq h_inv_max
  have h_norm_sum : ‖x t‖ ≤ β ‖x 0‖ t + γ M :=
    h_norm_max.trans (max_le (le_add_of_nonneg_right (hγ.nonneg hu.1))
      (le_add_of_nonneg_left (hβ.nonneg (norm_nonneg _) ht)))
  exact ⟨h_norm_max, h_norm_sum⟩

/-- **Asymptotic gain property from ISS Lyapunov dissipation** ([sontag1989]).
If `‖u t‖ ≤ M_inf` for all `t ≥ T₀` (`T₀ ≥ 0`, `M_inf ≥ 0`) along a trajectory obeying the Dini
ISS Lyapunov inequality on `[T₀, ∞)`, then for every `ε > 0` there exists `T ≥ T₀` such that
`‖x t‖ ≤ issGainK α₁ α₂ γ_u M_inf + ε` for all `t ≥ T`. -/
@[main_result, cite sontag1989
  "Sontag (1989), asymptotic gain property implied by ISS Lyapunov dissipation"]
theorem iss_asymptotic_gain_of_lyapunov_dini {V : E → ℝ} {α₁ α₂ α₃ γ_u : ℝ → ℝ}
    (hα₁ : ClassKInf α₁) (hα₂ : ClassKInf α₂) (hα₃ : ClassK α₃) (hγu : ClassK γ_u)
    (hVc : Continuous V) (hVbd : ∀ y : E, α₁ ‖y‖ ≤ V y ∧ V y ≤ α₂ ‖y‖)
    {x : ℝ → E} {u : ℝ → U} {T₀ M_inf : ℝ} (_hT₀ : 0 ≤ T₀) (hM_inf : 0 ≤ M_inf)
    (hx_cont : ContinuousOn x (Ici T₀)) (hu_tail : ∀ t ≥ T₀, ‖u t‖ ≤ M_inf)
    (hdiss : ∀ t ≥ T₀, γ_u ‖u t‖ ≤ ‖x t‖ → ∀ ε > 0, ∀ δ > 0,
      ∃ h ∈ Ioo 0 δ, V (x (t + h)) - V (x t) ≤ (-α₃ ‖x t‖ + ε) * h) :
    ∀ ε > 0, ∃ T ≥ T₀, ∀ t ≥ T, ‖x t‖ ≤ issGainK α₁ α₂ γ_u M_inf + ε := by
  obtain ⟨hβ, _, hiss⟩ := iss_of_lyapunov_dini (U := U) hα₁ hα₂ hα₃ hγu hVc hVbd
  intro ε hε
  let y : ℝ → E := fun s ↦ x (T₀ + s)
  let w : ℝ → U := fun s ↦ u (T₀ + s)
  have hy_cont : ContinuousOn y (Ici 0) :=
    hx_cont.comp (continuousOn_const.add continuousOn_id) fun _ hs ↦
      mem_Ici.mpr (by linarith [mem_Ici.mp hs])
  have hw_bd : InputSupBound w M_inf := ⟨hM_inf, fun s hs ↦ hu_tail (T₀ + s) (by linarith)⟩
  have hy_diss : ∀ s ≥ 0, γ_u ‖w s‖ ≤ ‖y s‖ → ∀ η > 0, ∀ δ > 0,
      ∃ h ∈ Ioo 0 δ, V (y (s + h)) - V (y s) ≤ (-α₃ ‖y s‖ + η) * h := by
    intro s hs hγ η hη δ hδ
    obtain ⟨h, hh, hstep⟩ := hdiss (T₀ + s) (by linarith) hγ η hη δ hδ
    refine ⟨h, hh, ?_⟩
    simpa [y, add_assoc] using hstep
  have h_tend := (hβ.tendsto_zero ‖y 0‖ (norm_nonneg _))
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp h_tend ε hε
  refine ⟨T₀ + max S 0, by linarith [le_max_right S 0], fun t ht ↦ ?_⟩
  let s := t - T₀
  have hs0 : 0 ≤ s := by linarith [le_max_right S 0]
  have hsS : S ≤ s := by linarith [le_max_left S 0]
  have hbound := (hiss y w M_inf hy_cont hw_bd hy_diss s hs0).2
  have hsmall := hS s hsS
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ.nonneg (norm_nonneg _) hs0)] at hsmall
  have hy_t : y s = x t := by dsimp only [y, s]; congr 1; ring
  rw [hy_t] at hbound
  linarith

/-- **Nonlinear nonadditive ISS bound for Carathéodory ODEs** ([sontag1995]).
Let `E, U` be real normed spaces with `E` complete, `f : E → U → E`, and `u : ℝ → U` a bounded
measurable control (`‖u t‖ ≤ M` on `[0, T]`, allowing jump discontinuities) such that
`t, y ↦ f y (u t)` satisfies `ODE.IsCaratheodoryLipschitzOn` on `[0, T]`. If `V : E → ℝ` is
locally Lipschitz, Fréchet-differentiable with `HasFDerivAt V (V' y) y`, radially unbounded
(`α₁ ‖y‖ ≤ V y ≤ α₂ ‖y‖` with `α₁, α₂ ∈ K_∞`), and satisfies Sontag's smooth ISS Lyapunov
inequality `γ_u ‖w‖ ≤ ‖y‖ → V' y (f y w) ≤ -α₃ ‖y‖`, then the Carathéodory solution
`x := hg.forwardSol x₀` satisfies `t ↦ V (x t)` absolutely continuous on `[0, T]` and
`‖x t‖ ≤ max (issDecayKL α₁ α₂ α₃ ‖x₀‖ t) (issGainK α₁ α₂ γ_u M)` for all `t ∈ [0, T]`. -/
@[main_result, cite sontag1995
  "Sontag and Wang (1995), smooth ISS Lyapunov characterization for nonlinear ODEs"]
theorem caratheodory_nonadditive_iss [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → U → E} {u : ℝ → U} {k : ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hg : ODE.IsCaratheodoryLipschitzOn (fun t y ↦ f y (u t)) 0 T k)
    (hu_bd : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M)
    {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} {α₁ α₂ α₃ γ_u : ℝ → ℝ}
    (hα₁ : ClassKInf α₁) (hα₂ : ClassKInf α₂) (hα₃ : ClassK α₃) (hγu : ClassK γ_u)
    (hVf : ∀ y : E, HasFDerivAt V (V' y) y)
    (hVlip : ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K V (closedBall 0 R))
    (hVbd : ∀ y : E, α₁ ‖y‖ ≤ V y ∧ V y ≤ α₂ ‖y‖)
    (hdiss : ∀ y : E, ∀ w : U, γ_u ‖w‖ ≤ ‖y‖ → V' y (f y w) ≤ -α₃ ‖y‖) (x₀ : E) :
    let x := hg.forwardSol x₀
    AbsolutelyContinuousOnInterval (fun t ↦ V (x t)) 0 T ∧
      ∀ t ∈ Icc 0 T,
        ‖x t‖ ≤ max (issDecayKL α₁ α₂ α₃ ‖x₀‖ t) (issGainK α₁ α₂ γ_u M) ∧
        ‖x t‖ ≤ issDecayKL α₁ α₂ α₃ ‖x₀‖ t + issGainK α₁ α₂ γ_u M := by
  intro x
  have hx_cont : ContinuousOn x (Icc 0 T) := hg.continuousOn_forwardSol x₀
  have hx_ac : AbsolutelyContinuousOnInterval x 0 T :=
    hg.absolutelyContinuousOnInterval_forwardSol x₀
  have hbdd : BddAbove ((fun t ↦ ‖x t‖) '' Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hx_cont.norm).bddAbove
  obtain ⟨R, hR⟩ := hbdd
  obtain ⟨K, hK⟩ := hVlip R
  have hmaps : MapsTo x (uIcc 0 T) (closedBall 0 R) := fun t ht ↦ by
    rw [mem_closedBall, dist_zero_right]
    exact hR ⟨t, uIcc_of_le hT ▸ ht, rfl⟩
  have hV_ac : AbsolutelyContinuousOnInterval (fun t ↦ V (x t)) 0 T :=
    hK.comp_absolutelyContinuousOnInterval hmaps hx_ac
  let ρ : ℝ → ℝ := fun w ↦ α₃ (ClassKInf.inv α₂ w)
  have hρ : ClassK ρ := hα₃.comp hα₂.inv_classKInf.toClassK
  let c : ℝ := α₂ (γ_u M)
  have hc : 0 ≤ c := hα₂.nonneg (hγu.nonneg hM)
  have hv_nn : ∀ s ∈ Icc 0 T, 0 ≤ V (x s) := fun s _ ↦
    (hα₁.nonneg (norm_nonneg _)).trans (hVbd (x s)).1
  have hderiv : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      c ≤ V (x s) → deriv (fun t ↦ V (x t)) s ≤ -ρ (V (x s)) := by
    filter_upwards [hg.forwardSol_ae_hasDerivAt x₀, ae_restrict_mem measurableSet_Icc]
      with s hs_d hs_mem hVs
    have hcomp : HasDerivAt (fun t ↦ V (x t)) ((V' (x s)) (f (x s) (u s))) s :=
      (hVf (x s)).comp_hasDerivAt s hs_d
    rw [hcomp.deriv]
    have hα₂_ge : α₂ (γ_u M) ≤ α₂ ‖x s‖ := hVs.trans (hVbd (x s)).2
    have hx_ge_M : γ_u M ≤ ‖x s‖ :=
      (hα₂.le_iff (hγu.nonneg hM) (norm_nonneg _)).mp hα₂_ge
    have hγu_le : γ_u ‖u s‖ ≤ γ_u M :=
      (hγu.le_iff (norm_nonneg _) hM).mpr (hu_bd s hs_mem)
    have h_step : (V' (x s)) (f (x s) (u s)) ≤ -α₃ ‖x s‖ :=
      hdiss (x s) (u s) (hγu_le.trans hx_ge_M)
    have hinv_le : ClassKInf.inv α₂ (V (x s)) ≤ ‖x s‖ := by
      have h1 := (hα₂.inv_classKInf.le_iff (hv_nn s hs_mem)
        (hα₂.nonneg (norm_nonneg _))).mpr (hVbd (x s)).2
      rwa [hα₂.inv_apply (norm_nonneg _)] at h1
    have hρ_le : ρ (V (x s)) ≤ α₃ ‖x s‖ :=
      (hα₃.le_iff (hα₂.inv_nonneg (hv_nn s hs_mem)) (norm_nonneg _)).mpr hinv_le
    linarith
  have hβ : ClassKL (issDecayKL α₁ α₂ α₃) := issDecayKL_classKL hα₁ hα₂ hα₃
  have hγ : ClassK (issGainK α₁ α₂ γ_u) := issGainK_classK hα₁ hα₂ hγu
  refine ⟨hV_ac, fun t ht ↦ ?_⟩
  have hV_iss : V (x t) ≤ max (dissipationKL ρ (V (x 0)) t) c :=
    scalar_ac_iss_bound ht hc hρ hV_ac hv_nn hderiv
  have hx0 : x 0 = x₀ := hg.forwardSol_initial x₀
  rw [hx0] at hV_iss
  have hV0_le : V x₀ ≤ α₂ ‖x₀‖ := (hVbd x₀).2
  have hKL_mono : dissipationKL ρ (V x₀) t ≤ dissipationKL ρ (α₂ ‖x₀‖) t :=
    ((dissipationKL_classKL hρ).classK t ht.1).le_iff
      ((hα₁.nonneg (norm_nonneg _)).trans (hVbd x₀).1) (hα₂.nonneg (norm_nonneg _)) |>.mpr hV0_le
  have hV_le : V (x t) ≤ max (dissipationKL ρ (α₂ ‖x₀‖) t) c :=
    hV_iss.trans (max_le_max hKL_mono le_rfl)
  have h_inv_max : ClassKInf.inv α₁ (max (dissipationKL ρ (α₂ ‖x₀‖) t) c) =
      max (issDecayKL α₁ α₂ α₃ ‖x₀‖ t) (issGainK α₁ α₂ γ_u M) := by
    rcases le_total (dissipationKL ρ (α₂ ‖x₀‖) t) c with hle | hle
    · have h_rhs : issDecayKL α₁ α₂ α₃ ‖x₀‖ t ≤ issGainK α₁ α₂ γ_u M :=
        (hα₁.inv_classKInf.le_iff
          ((dissipationKL_classKL hρ).nonneg (hα₂.nonneg (norm_nonneg _)) ht.1) hc).mpr hle
      rw [max_eq_right hle, max_eq_right h_rhs]; rfl
    · have h_rhs : issGainK α₁ α₂ γ_u M ≤ issDecayKL α₁ α₂ α₃ ‖x₀‖ t :=
        (hα₁.inv_classKInf.le_iff hc
          ((dissipationKL_classKL hρ).nonneg (hα₂.nonneg (norm_nonneg _)) ht.1)).mpr hle
      rw [max_eq_left hle, max_eq_left h_rhs]; rfl
  have h_norm_max : ‖x t‖ ≤ max (issDecayKL α₁ α₂ α₃ ‖x₀‖ t) (issGainK α₁ α₂ γ_u M) := by
    have h1 : ClassKInf.inv α₁ (V (x t)) ≤
        ClassKInf.inv α₁ (max (dissipationKL ρ (α₂ ‖x₀‖) t) c) :=
      (hα₁.inv_classKInf.le_iff (hv_nn t ht) (le_max_of_le_right hc)).mpr hV_le
    have h2 : ‖x t‖ ≤ ClassKInf.inv α₁ (V (x t)) := by
      have := (hα₁.inv_classKInf.le_iff (hα₁.nonneg (norm_nonneg _)) (hv_nn t ht)).mpr
        (hVbd (x t)).1
      rwa [hα₁.inv_apply (norm_nonneg _)] at this
    exact (h2.trans h1).trans_eq h_inv_max
  have h_norm_sum : ‖x t‖ ≤ issDecayKL α₁ α₂ α₃ ‖x₀‖ t + issGainK α₁ α₂ γ_u M :=
    h_norm_max.trans (max_le (le_add_of_nonneg_right (hγ.nonneg hM))
      (le_add_of_nonneg_left (hβ.nonneg (norm_nonneg _) ht.1)))
  exact ⟨h_norm_max, h_norm_sum⟩

end MainISS

end OptimizationDynamics
