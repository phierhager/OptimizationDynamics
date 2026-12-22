/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OptimizationDynamics.Foundations.Analysis.ODE.MaximalLocal
public import OptimizationDynamics.OptimalControl.OpenLoop
import OptimizationDynamics.Foundations.Analysis.ODE.BanachNagumo
import OptimizationDynamics.Foundations.Analysis.ODE.ForwardInvariance

/-! # Local, explosive, differentiable, and viable control-to-state operators

Deepens `OptimizationDynamics.OptimalControl.OpenLoop` to upgrade roadmap item **13.05** to
`Checked` in arbitrary real Banach and Hilbert spaces:

## Main results
- `OptimizationDynamics.OptimalControl.local_control_to_state_maximal_existence`: maximal forward
  existence interval and compact-set escape for locally Carathéodory controlled ODEs on open
  subsets of arbitrary real Banach spaces.
- `OptimizationDynamics.OptimalControl.local_control_to_state_blowup_alternative`: finite-time
  norm blow-up alternative for explosive locally Carathéodory controlled ODEs on arbitrary real
  Banach spaces.
- `OptimizationDynamics.OptimalControl.local_control_to_state_continuous_dependence`: local
  openness of the existence interval and exponential Gronwall stability in `(x₀, u)` around a
  reference trajectory.
- `OptimizationDynamics.OptimalControl.control_to_state_has_fderiv_at_initial`: Fréchet
  differentiability of the Banach-space control-to-state map with respect to the initial state via
  the linearized variational equation.
- `OptimizationDynamics.OptimalControl.control_to_state_has_fderiv_at_param`: joint Fréchet
  differentiability of a parameterized Banach-space control-to-state map `(x₀, p) ↦ x(t)`.
- `OptimizationDynamics.OptimalControl.local_viable_control_to_state_banach`: Martin local
  state-constrained viable control-to-state operator on arbitrary closed subsets of real Banach
  spaces.
- `OptimizationDynamics.OptimalControl.maximal_control_to_state_invariance_hilbert`: forward
  invariance of arbitrary closed subsets along maximal controlled Carathéodory trajectories in
  real Hilbert spaces.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Metric OptimizationDynamics.VariationalAnalysis
open scoped Topology InnerProductSpace

namespace OptimizationDynamics.OptimalControl

section LocalControlled

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace U]

/-- A locally Carathéodory-Lipschitz controlled ODE system on an open state domain `stateDomain`
of a real Banach space `E`, allowing finite-time escape and blow-up. -/
structure LocalControlledCaratheodorySystem (E U : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace U] where
  /-- Controlled vector field `f(t, x, u)`. -/
  f : ℝ → E → U → E
  /-- Open state domain (e.g., `Set.univ` for unconstrained explosive systems). -/
  stateDomain : Set E
  /-- Admissible control values at time `t`. -/
  admissible : ℝ → Set U
  /-- Openness of the state domain. -/
  isOpen_stateDomain : IsOpen stateDomain
  /-- Local Carathéodory regularity on cylinders `[t₀ - δ, t₀ + δ] × closedBall x₀ r` uniformly
  over admissible controls. -/
  exists_local_box : ∀ ⦃t₀ : ℝ⦄ ⦃x₀ : E⦄, x₀ ∈ stateDomain →
    ∃ δ > 0, ∃ r > 0, ∃ k m : ℝ → ℝ,
      closedBall x₀ r ⊆ stateDomain ∧
      IntegrableOn k (Icc (t₀ - δ) (t₀ + δ)) ∧
      (∀ᵐ s ∂volume.restrict (Icc (t₀ - δ) (t₀ + δ)), 0 ≤ k s) ∧
      IntegrableOn m (Icc (t₀ - δ) (t₀ + δ)) ∧
      (∀ y ∈ closedBall x₀ r, ∀ {u : ℝ → U}, Measurable u →
        (∀ᵐ s ∂volume.restrict (Icc (t₀ - δ) (t₀ + δ)), u s ∈ admissible s) →
        AEStronglyMeasurable (fun s ↦ f s y (u s)) (volume.restrict (Icc (t₀ - δ) (t₀ + δ)))) ∧
      (∀ᵐ s ∂volume.restrict (Icc (t₀ - δ) (t₀ + δ)), ∀ u₀ ∈ admissible s,
        ∀ y ∈ closedBall x₀ r, ‖f s y u₀‖ ≤ m s) ∧
      (∀ᵐ s ∂volume.restrict (Icc (t₀ - δ) (t₀ + δ)), ∀ u₀ ∈ admissible s,
        ∀ y ∈ closedBall x₀ r, ∀ z ∈ closedBall x₀ r,
          ‖f s y u₀ - f s z u₀‖ ≤ k s * ‖y - z‖)

namespace LocalControlledCaratheodorySystem

variable (S : LocalControlledCaratheodorySystem E U)

/-- Every globally measurable a.e.-admissible control induces a local Carathéodory field. -/
theorem isLocalCaratheodoryOn {u : ℝ → U} (hu_meas : Measurable u)
    (hu_adm : ∀ᵐ t, u t ∈ S.admissible t) :
    ODE.IsLocalCaratheodoryOn S.stateDomain (fun t x ↦ S.f t x (u t)) where
  isOpen := S.isOpen_stateDomain
  exists_local_box := by
    intro t₀ x₀ hx₀
    obtain ⟨δ, hδ, r, hr, k, m, hsub, hk_i, hk_nn, hm_i, hf_m, hm_b, hlip⟩ :=
      S.exists_local_box (t₀ := t₀) hx₀
    have hu_res : ∀ᵐ s ∂volume.restrict (Icc (t₀ - δ) (t₀ + δ)), u s ∈ S.admissible s :=
      ae_restrict_of_ae hu_adm
    refine ⟨δ, hδ, r, hr, k, m, hsub, hk_i, hk_nn, hm_i,
      fun y hy ↦ hf_m y hy hu_meas hu_res, ?_, ?_⟩
    · filter_upwards [hm_b, hu_res] with s hb hsu y hy
      exact hb (u s) hsu y hy
    · filter_upwards [hlip, hu_res] with s hl hsu y hy z hz
      exact hl (u s) hsu y hy z hz

variable [CompleteSpace E]

/-- **Maximal forward existence and compact escape for local controlled Carathéodory ODEs
(`13.05`).** For any locally Carathéodory controlled system on an open subset of an arbitrary real
Banach space `E`, any initial `(t₀, x₀)` in `S.stateDomain`, and any measurable a.e.-admissible
control `u`, there exist a maximal forward existence time `T_max > t₀` and a unique canonical
trajectory solving the controlled ODE on every `[t₀, b]` with `b < T_max` and escaping every
compact `K ⊆ S.stateDomain` if `T_max < ⊤`.
Adapted from [coddington1955] (differs from the finite-dimensional uncontrolled statement by
handling controlled Carathéodory systems on arbitrary real Banach spaces). -/
@[main_result, cite coddington1955
  "Chapter 2, maximal Caratheodory continuation for controlled ODEs" (relation := adapted)]
theorem local_control_to_state_maximal_existence
    (t₀ : ℝ) {x₀ : E} (hx₀ : x₀ ∈ S.stateDomain)
    {u : ℝ → U} (hu_meas : Measurable u) (hu_adm : ∀ᵐ t, u t ∈ S.admissible t) :
    let fu : ℝ → E → E := fun t x ↦ S.f t x (u t)
    (t₀ : EReal) < ODE.caraMaxTime S.stateDomain fu t₀ x₀ ∧
    ODE.caraMaxSol S.stateDomain fu t₀ x₀ t₀ = x₀ ∧
    (∀ b : ℝ, t₀ < b → (b : EReal) < ODE.caraMaxTime S.stateDomain fu t₀ x₀ →
      ODE.IsLocalCaratheodorySol S.stateDomain fu t₀ b x₀
        (ODE.caraMaxSol S.stateDomain fu t₀ x₀)) ∧
    (∀ T : ℝ, ODE.caraMaxTime S.stateDomain fu t₀ x₀ = (T : EReal) →
      ∀ K : Set E, IsCompact K → K ⊆ S.stateDomain →
        ∀ᶠ t in 𝓝[<] T, ODE.caraMaxSol S.stateDomain fu t₀ x₀ t ∉ K) := by
  exact ODE.caratheodory_maximal_forward_extension
    (S.isLocalCaratheodoryOn hu_meas hu_adm) t₀ hx₀

omit [MeasurableSpace U] in
private theorem localCaratheodory_ftc {Uset : Set E} {fu : ℝ → E → E}
    (hf : ODE.IsLocalCaratheodoryOn Uset fu) {t₀ b : ℝ} {x₀ : E} {γ : ℝ → E}
    (hsol : ODE.IsLocalCaratheodorySol Uset fu t₀ b x₀ γ)
    {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    IntegrableOn (fun r ↦ fu r (γ r)) (Icc s t) ∧
      γ t - γ s = ∫ r in s..t, fu r (γ r) := by
  have hγ_cont : ContinuousOn γ (Icc s t) :=
    hsol.2.1.continuousOn.mono (by
      rw [uIcc_of_le hsol.1.le]; exact Icc_subset_Icc hs ht)
  -- Local FTC on any subinterval `[a₁, b₁] ⊆ [s, t]` lying in a single Carathéodory box.
  have hbox_ftc : ∀ c ∈ Icc s t, ∃ δ > 0, ∀ a₁ b₁ : ℝ,
      s ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ t → c - δ ≤ a₁ → b₁ ≤ c + δ →
      IntegrableOn (fun r ↦ fu r (γ r)) (Icc a₁ b₁) ∧
        γ b₁ - γ a₁ = ∫ r in a₁..b₁, fu r (γ r) := by
    intro c hc
    have hγc_U : γ c ∈ Uset := hsol.2.2.2.1 c ⟨hs.trans hc.1, hc.2.trans ht⟩
    obtain ⟨δ₀, hδ₀, r₀, hr₀, k, m, _, hk_i, hk_nn, hm_i, hf_m, hm_b, hlip⟩ :=
      hf.exists_local_box (t₀ := c) hγc_U
    have hcw : ContinuousWithinAt γ (Icc s t) c := hγ_cont c hc
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
      (hcw (Metric.closedBall_mem_nhds (γ c) hr₀))
    let δ := min δ₀ (ρ / 2)
    have hδ : 0 < δ := lt_min hδ₀ (by positivity)
    refine ⟨δ, hδ, fun a₁ b₁ ha₁ hab₁ hb₁ ha₁c hb₁c ↦ ?_⟩
    have hsub_box : Icc a₁ b₁ ⊆ Icc (c - δ₀) (c + δ₀) :=
      Icc_subset_Icc (by linarith [min_le_left δ₀ (ρ / 2)]) (by linarith [min_le_left δ₀ (ρ / 2)])
    have hsub_st : Icc a₁ b₁ ⊆ Icc s t := Icc_subset_Icc ha₁ hb₁
    have hsub_t0b : Icc a₁ b₁ ⊆ Icc t₀ b := Icc_subset_Icc (hs.trans ha₁) (hb₁.trans ht)
    have hγ_ball : ∀ r ∈ Icc a₁ b₁, γ r ∈ closedBall (γ c) r₀ := fun r hr ↦ by
      apply hρ_sub
      refine ⟨?_, hsub_st hr⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : c - ρ / 2 ≤ r := by linarith [hr.1, min_le_right δ₀ (ρ / 2)]
      have h2 : r ≤ c + ρ / 2 := by linarith [hr.2, min_le_right δ₀ (ρ / 2)]
      exact ⟨by linarith, by linarith⟩
    let ft : ℝ → E → E := fun τ y ↦ fu τ (ODE.retractBall (γ c) r₀ y)
    have hcar : ODE.IsCaratheodoryLipschitzOn ft a₁ b₁ (fun τ ↦ 2 * k τ) := by
      refine ⟨hab₁, (hk_i.mono_set hsub_box).const_mul 2, ?_, ?_, ?_, ?_⟩
      · exact (ae_restrict_of_ae_restrict_of_subset hsub_box hk_nn).mono
          fun _ h ↦ mul_nonneg zero_le_two h
      · intro y
        exact (hf_m _ (ODE.retractBall_mem_closedBall hr₀.le)).mono_measure
          (Measure.restrict_mono hsub_box le_rfl)
      · refine (hm_i.mono_set hsub_box).mono'
          ((hf_m _ (ODE.retractBall_mem_closedBall hr₀.le)).mono_measure
            (Measure.restrict_mono hsub_box le_rfl)) ?_
        exact (ae_restrict_of_ae_restrict_of_subset hsub_box hm_b).mono
          fun _ hb ↦ hb _ (ODE.retractBall_mem_closedBall hr₀.le)
      · have hret := ODE.lipschitzWith_retractBall (γ c) hr₀.le
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_box hk_nn,
          ae_restrict_of_ae_restrict_of_subset hsub_box hlip] with τ hk0 hl y z
        have h1 := hl (ODE.retractBall (γ c) r₀ y) (ODE.retractBall_mem_closedBall hr₀.le)
          (ODE.retractBall (γ c) r₀ z) (ODE.retractBall_mem_closedBall hr₀.le)
        have hd := hret.dist_le_mul y z
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat] at hd
        calc ‖ft τ y - ft τ z‖ ≤ k τ * ‖ODE.retractBall (γ c) r₀ y - ODE.retractBall (γ c) r₀ z‖ :=
                h1
          _ ≤ k τ * (2 * ‖y - z‖) := mul_le_mul_of_nonneg_left hd hk0
          _ = (2 * k τ) * ‖y - z‖ := by ring
    have hγ_c : ContinuousOn γ (Icc a₁ b₁) := hγ_cont.mono hsub_st
    have hft_int : IntegrableOn (fun τ ↦ ft τ (γ τ)) (Icc a₁ b₁) := hcar.integrableOn_comp hγ_c
    have hfu_eq : EqOn (fun τ ↦ ft τ (γ τ)) (fun τ ↦ fu τ (γ τ)) (Icc a₁ b₁) := fun τ hτ ↦ by
      simp [ft, ODE.retractBall_of_mem (hγ_ball τ hτ)]
    have hfu_int : IntegrableOn (fun τ ↦ fu τ (γ τ)) (Icc a₁ b₁) :=
      hft_int.congr_fun hfu_eq measurableSet_Icc
    have hAC : AbsolutelyContinuousOnInterval γ a₁ b₁ :=
      hsol.2.1.mono (by rw [uIcc_of_le hab₁, uIcc_of_le hsol.1.le]; exact hsub_t0b)
    have hder : ∀ᵐ τ ∂volume.restrict (Icc a₁ b₁), HasDerivAt γ (fu τ (γ τ)) τ :=
      ae_restrict_of_ae_restrict_of_subset hsub_t0b hsol.2.2.2.2
    have hiff := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab₁ hfu_int).mp ⟨hAC, hder⟩ b₁ (right_mem_Icc.mpr hab₁)
    exact ⟨hfu_int, (eq_sub_of_add_eq' hiff.symm).symm⟩
  -- Finite open cover + Lebesgue number on compact `Icc s t` → uniform mesh `N`.
  classical
  choose δ hδ_pos hδ_ftc using fun c : Icc s t ↦ hbox_ftc c.1 c.2
  obtain ⟨ε, hε_pos, hε_leb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun c : Icc s t ↦ isOpen_ball (x := c.1) (ε := δ c))
    (fun r hr ↦ mem_iUnion.mpr ⟨⟨r, hr⟩, mem_ball_self (hδ_pos ⟨r, hr⟩)⟩)
  by_cases hEq : s = t
  · subst hEq; exact ⟨by simp, by simp⟩
  have hlt : s < t := lt_of_le_of_ne hst hEq
  obtain ⟨N, hN_lt⟩ := exists_nat_gt ((t - s) / ε)
  have hN_pos : 0 < N := by
    by_contra h0; push Not at h0
    have : N = 0 := Nat.eq_zero_of_le_zero h0
    subst this; simp at hN_lt; linarith [div_pos (sub_pos.mpr hlt) hε_pos]
  let h : ℝ := (t - s) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hN_pos)
  have hh_lt : h < ε := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have := (div_lt_iff₀ hε_pos).mp hN_lt
    linarith
  let grid (j : ℕ) : ℝ := s + (j : ℝ) * h
  have hgrid_mem : ∀ j ≤ N, grid j ∈ Icc s t := fun j hj ↦ by
    refine ⟨by dsimp only [grid]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hh_pos.le], ?_⟩
    dsimp only [grid]
    have h1 : (j : ℝ) * h ≤ (N : ℝ) * h :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hh_pos.le
    have h2 : (N : ℝ) * h = t - s := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')
    linarith
  have hstep : ∀ j < N,
      IntegrableOn (fun r ↦ fu r (γ r)) (Icc (grid j) (grid (j + 1))) ∧
        γ (grid (j + 1)) - γ (grid j) = ∫ r in grid j..grid (j + 1), fu r (γ r) := by
    intro j hj
    obtain ⟨c, hc_sub⟩ := hε_leb (grid j) (hgrid_mem j hj.le)
    have h1 : grid j ∈ ball c.1 (δ c) := hc_sub (mem_ball_self hε_pos)
    have h2 : grid (j + 1) ∈ ball c.1 (δ c) := hc_sub (by
      rw [Metric.mem_ball, Real.dist_eq]
      have : grid (j + 1) - grid j = h := by dsimp only [grid]; push_cast; ring
      rw [this, abs_of_pos hh_pos]; exact hh_lt)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h1 h2
    exact hδ_ftc c (grid j) (grid (j + 1)) (hgrid_mem j hj.le).1
      (by dsimp only [grid]; push_cast; linarith) (hgrid_mem (j + 1) hj).2
      (by linarith) (by linarith)
  have hind : ∀ m ≤ N,
      IntegrableOn (fun r ↦ fu r (γ r)) (Icc s (grid m)) ∧
        γ (grid m) - γ s = ∫ r in s..grid m, fu r (γ r) := by
    intro m
    induction m with
    | zero => intro _; simp [grid]
    | succ m ih =>
      intro hm
      obtain ⟨hi_prev, hftc_prev⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨hi_step, hftc_step⟩ := hstep m hm
      have hs_m : s ≤ grid m := (hgrid_mem m (Nat.le_of_succ_le hm)).1
      have hm_s : grid m ≤ grid (m + 1) := by dsimp only [grid]; push_cast; linarith
      have hunion : Icc s (grid (m + 1)) = Icc s (grid m) ∪ Icc (grid m) (grid (m + 1)) :=
        (Icc_union_Icc_eq_Icc hs_m hm_s).symm
      have hi_all : IntegrableOn (fun r ↦ fu r (γ r)) (Icc s (grid (m + 1))) := by
        rw [hunion]; exact hi_prev.union hi_step
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hs_m).mpr hi_prev)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hm_s).mpr hi_step)
      refine ⟨hi_all, ?_⟩
      rw [← hadd, ← hftc_prev, ← hftc_step]; abel
  have hgridN : grid N = t := by
    dsimp only [grid, h]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')]; ring
  simpa only [hgridN] using hind N le_rfl

/-- **Finite-time norm blow-up alternative for explosive controlled Carathéodory ODEs (`13.05`).**
On an arbitrary real Banach space `E` (no finite dimension or properness assumed), suppose
`S.stateDomain = univ` and the controlled vector field is bounded on every bounded time-state
cylinder by an `L¹` envelope `m`. If the maximal forward existence time `T_max` is finite (`= T`),
then `‖x(t)‖ → +∞` as `t → T⁻`.
Adapted from [coddington1955] (differs from the finite-dimensional compact-escape criterion by
using uniform bounded-ball `L¹` envelopes to prove norm blow-up in arbitrary Banach spaces). -/
@[main_result, cite coddington1955
  "Chapter 2, blow-up alternative for explosive controlled Caratheodory ODEs"
  (relation := adapted)]
theorem local_control_to_state_blowup_alternative
    (hdom : S.stateDomain = univ)
    (hbdd : ∀ a b R : ℝ, a ≤ b → 0 ≤ R → ∃ m : ℝ → ℝ,
      IntegrableOn m (Icc a b) ∧
      ∀ᵐ s ∂volume.restrict (Icc a b), ∀ u₀ ∈ S.admissible s,
        ∀ y : E, ‖y‖ ≤ R → ‖S.f s y u₀‖ ≤ m s)
    (t₀ T : ℝ) (x₀ : E) {u : ℝ → U} (hu_meas : Measurable u)
    (hu_adm : ∀ᵐ t, u t ∈ S.admissible t)
    (hmax : ODE.caraMaxTime S.stateDomain (fun t x ↦ S.f t x (u t)) t₀ x₀ = (T : EReal)) :
    Tendsto (fun t ↦ ‖ODE.caraMaxSol S.stateDomain (fun t x ↦ S.f t x (u t)) t₀ x₀ t‖)
      (𝓝[<] T) atTop := by
  set fu : ℝ → E → E := fun t x ↦ S.f t x (u t)
  set γ : ℝ → E := ODE.caraMaxSol S.stateDomain fu t₀ x₀
  have hf := S.isLocalCaratheodoryOn hu_meas hu_adm
  have hx₀ : x₀ ∈ S.stateDomain := hdom.symm ▸ mem_univ x₀
  have hex := ODE.caratheodory_maximal_forward_extension hf t₀ hx₀
  have ht₀_T : t₀ < T := by
    have := hex.1
    rwa [hmax, EReal.coe_lt_coe_iff] at this
  rw [Filter.tendsto_atTop]
  intro R
  let R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  -- If `‖γ t‖ ≤ R'` frequently as `t → T⁻`, then `γ` is bounded on `[t₀, T)` and Cauchy!
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∃ᶠ t in 𝓝[<] T, ‖γ t‖ < R := hnot.mono fun _ ht ↦ lt_of_not_ge ht
  -- Better: obtain an `L¹` bound on `closedBall 0 (R' + 1)` over `[t₀, T]`.
  obtain ⟨m, hm_int, hm_bd⟩ := hbdd t₀ T (R' + 1) ht₀_T.le (by linarith)
  have hm_bd_u : ∀ᵐ s ∂volume.restrict (Icc t₀ T),
      ∀ y : E, ‖y‖ ≤ R' + 1 → ‖fu s y‖ ≤ m s := by
    filter_upwards [hm_bd, ae_restrict_of_ae hu_adm] with s hs hsu y hy
    exact hs (u s) hsu y hy
  have hm_uIcc : IntegrableOn m (uIcc t₀ T) := by rwa [uIcc_of_le ht₀_T.le]
  have hprim_cont : ContinuousOn (fun t ↦ ∫ s in t₀..t, m s) (Icc t₀ T) := by
    have := intervalIntegral.continuousOn_primitive_interval hm_uIcc
    rwa [uIcc_of_le ht₀_T.le] at this
  have hprim_lim : Tendsto (fun t ↦ ∫ s in t..T, m s) (𝓝[Icc t₀ T] T) (𝓝 0) := by
    have h1 := (hprim_cont T (right_mem_Icc.mpr ht₀_T.le)).tendsto
    have h2 : Tendsto (fun t ↦ (∫ s in t₀..T, m s) - ∫ s in t₀..t, m s)
        (𝓝[Icc t₀ T] T) (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := ∫ s in t₀..T, m s)).sub h1
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hi1 : IntervalIntegrable m volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hm_int.mono_set (Icc_subset_Icc_right ht.2))
    have hi2 : IntervalIntegrable m volume t T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hm_int.mono_set (Icc_subset_Icc_left ht.1))
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  obtain ⟨η, hη, hη_small⟩ := Metric.mem_nhdsWithin_iff.mp
    (hprim_lim (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / 2 by norm_num)))
  -- Pick `t₁ ∈ (max t₀ (T - η/2), T)` with `‖γ t₁‖ ≤ R'`.
  have hmem_nhds : Ioo (max t₀ (T - η / 2)) T ∈ 𝓝[<] T :=
    Ioo_mem_nhdsLT (max_lt ht₀_T (by linarith))
  obtain ⟨t₁, ht₁_lt, ht₁_Ioo⟩ := (hfreq.and_eventually hmem_nhds).exists
  have ht₁_R' : ‖γ t₁‖ ≤ R' := (ht₁_lt.le).trans (le_max_left R 0)
  have ht₁_t₀ : t₀ < t₁ := (le_max_left _ _).trans_lt ht₁_Ioo.1
  have ht₁_T : t₁ < T := ht₁_Ioo.2
  have htail_lt : ∀ t ∈ Icc t₁ T, ∫ s in t₁..t, m s < 1 / 2 := by
    have hm_nn : ∀ᵐ s ∂volume.restrict (Icc t₀ T), 0 ≤ m s := by
      filter_upwards [hm_bd_u] with s hs
      exact (norm_nonneg (fu s 0)).trans (hs 0 (by simpa only [norm_zero] using by linarith))
    intro t ht
    have hball : dist t₁ T < η := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_T), neg_sub]
      linarith [(le_max_right _ _).trans_lt ht₁_Ioo.1]
    have hT_int : |∫ s in t₁..T, m s| < 1 / 2 := by
      have h := hη_small ⟨hball, ⟨ht₁_t₀.le, ht₁_T.le⟩⟩
      simpa only [mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] using h
    have hmono : ∫ s in t₁..t, m s ≤ ∫ s in t₁..T, m s := by
      have hi1 : IntervalIntegrable m volume t₁ t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hm_int.mono_set (Icc_subset_Icc ht₁_t₀.le ht.2))
      have hi2 : IntervalIntegrable m volume t T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
          (hm_int.mono_set (Icc_subset_Icc (ht₁_t₀.le.trans ht.1) le_rfl))
      have hnn : 0 ≤ ∫ s in t..T, m s := by
        refine intervalIntegral.integral_nonneg_of_ae_restrict ht.2 ?_
        exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc (ht₁_t₀.le.trans ht.1) le_rfl)
          hm_nn
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    exact hmono.trans_lt (lt_of_abs_lt hT_int)
  -- Show `‖γ t‖ ≤ R' + 1` for all `t ∈ [t₁, T)` by contradiction at the first exit from `R' + 1/2`.
  have hstay : ∀ t ∈ Ico t₁ T, ‖γ t‖ ≤ R' + 1 := by
    intro t ht
    by_contra hgt
    have hgt' : R' + 1 < ‖γ t‖ := lt_of_not_ge hgt
    have hsol_t := hex.2.2.1 t (ht₁_t₀.trans_le ht.1) (by rw [hmax]; exact EReal.coe_lt_coe ht.2)
    have hcont : ContinuousOn (fun s ↦ ‖γ s‖) (Icc t₁ t) :=
      ((hsol_t.2.1.continuousOn.mono (by
        rw [uIcc_of_le (ht₁_t₀.trans_le ht.1).le]
        exact Icc_subset_Icc_left ht₁_t₀.le))).norm
    let Sbad : Set ℝ := {s ∈ Icc t₁ t | R' + 1 ≤ ‖γ s‖}
    have hSbad_ne : Sbad.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hgt'.le⟩
    have hSbad_closed : IsClosed Sbad := by
      have : Sbad = (Icc t₁ t) ∩ (fun s ↦ ‖γ s‖) ⁻¹' Ici (R' + 1) := rfl
      rw [this]
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hSbad_bdd : BddBelow Sbad := ⟨t₁, fun _ hs ↦ hs.1.1⟩
    let τ := sInf Sbad
    have hτ_mem : τ ∈ Sbad := hSbad_closed.csInf_mem hSbad_ne hSbad_bdd
    have hτ_norm : R' + 1 ≤ ‖γ τ‖ := hτ_mem.2
    have hτ_le_norm : ∀ s ∈ Icc t₁ τ, ‖γ s‖ ≤ R' + 1 := by
      intro s hs
      by_cases hst : s = τ
      · subst hst
        by_contra hbig
        have hbig' : R' + 1 < ‖γ τ‖ := lt_of_not_ge hbig
        have hτ_gt_t₁ : t₁ < τ := by
          refine lt_of_le_of_ne hτ_mem.1.1 ?_
          intro heq; rw [← heq] at hbig'; linarith
        have hnhds : {r : ℝ | R' + 1 < ‖γ r‖} ∈ 𝓝[Icc t₁ t] τ :=
          (hcont τ hτ_mem.1) (Ioi_mem_nhds hbig')
        obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
        let s' := max t₁ (τ - ρ / 2)
        have hs'_lt : s' < τ := max_lt hτ_gt_t₁ (by linarith)
        have hs'_mem : s' ∈ Icc t₁ t := ⟨le_max_left _ _, hs'_lt.le.trans hτ_mem.1.2⟩
        have hs'_ball : dist s' τ < ρ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt), neg_sub]
          linarith [le_max_right t₁ (τ - ρ / 2)]
        have hs'_gt : R' + 1 < ‖γ s'‖ := hρ_sub ⟨hs'_ball, hs'_mem⟩
        have hs'_bad : s' ∈ Sbad := ⟨hs'_mem, hs'_gt.le⟩
        exact (csInf_le hSbad_bdd hs'_bad).not_gt hs'_lt
      · have hs_lt : s < τ := lt_of_le_of_ne hs.2 hst
        by_contra hbig
        have hs_bad : s ∈ Sbad := ⟨⟨hs.1, hs.2.trans hτ_mem.1.2⟩, (lt_of_not_ge hbig).le⟩
        exact (csInf_le hSbad_bdd hs_bad).not_gt hs_lt
    -- Integrate `γ' = fu s (γ s)` on `[t₁, τ]`.
    have hsub_t : Icc t₁ τ ⊆ Icc t₀ t := Icc_subset_Icc ht₁_t₀.le hτ_mem.1.2
    have hsub_T : Icc t₁ τ ⊆ Icc t₀ T := hsub_t.trans (Icc_subset_Icc_right ht.2.le)
    have ⟨h_fu_int, hftc⟩ := localCaratheodory_ftc hf hsol_t ht₁_t₀.le hτ_mem.1.1 hτ_mem.1.2
    have hdiff_le : ‖γ τ - γ t₁‖ ≤ ∫ s in t₁..τ, m s := by
      rw [hftc]
      calc ‖∫ s in t₁..τ, fu s (γ s)‖
          ≤ ∫ s in t₁..τ, ‖fu s (γ s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hτ_mem.1.1
        _ ≤ ∫ s in t₁..τ, m s := by
            refine intervalIntegral.integral_mono_ae_restrict hτ_mem.1.1
              ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ_mem.1.1).mpr h_fu_int.norm)
              ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ_mem.1.1).mpr
                (hm_int.mono_set hsub_T)) ?_
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_T hm_bd_u,
              ae_restrict_mem measurableSet_Icc] with s hs hsm
            exact hs (γ s) (hτ_le_norm s hsm)
    have htri : ‖γ τ‖ ≤ ‖γ t₁‖ + ‖γ τ - γ t₁‖ := by
      simpa only [add_sub_cancel] using norm_add_le (γ t₁) (γ τ - γ t₁)
    have hsmall : ∫ s in t₁..τ, m s < 1 / 2 := htail_lt τ ⟨hτ_mem.1.1, hτ_mem.1.2.trans ht.2.le⟩
    linarith
  -- Now `‖γ t‖ ≤ R' + 1` on `[t₁, T)` and `fu` is `m`-bounded, so `γ(t) → x_T` as `t → T⁻`!
  -- Extend past `T` using local existence at `(T, x_T)` to contradict `caraMaxTime = T`.
  have hcauchy_bound : ∀ s t : ℝ, t₁ ≤ s → s ≤ t → t < T → ‖γ t - γ s‖ ≤ ∫ r in s..t, m r := by
    intro s t h1 hst h2
    have hsol := hex.2.2.1 t (ht₁_t₀.trans_le (h1.trans hst))
      (by rw [hmax]; exact EReal.coe_lt_coe h2)
    have hsub_t : Icc s t ⊆ Icc t₀ t := Icc_subset_Icc (ht₁_t₀.le.trans h1) le_rfl
    have hsub_T : Icc s t ⊆ Icc t₀ T := hsub_t.trans (Icc_subset_Icc_right h2.le)
    have ⟨h_fu_int, hftc⟩ := localCaratheodory_ftc hf hsol (ht₁_t₀.le.trans h1) hst le_rfl
    rw [hftc]
    calc ‖∫ r in s..t, fu r (γ r)‖
        ≤ ∫ r in s..t, ‖fu r (γ r)‖ := intervalIntegral.norm_integral_le_integral_norm hst
      _ ≤ ∫ r in s..t, m r := by
          refine intervalIntegral.integral_mono_ae_restrict hst
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr h_fu_int.norm)
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr (hm_int.mono_set hsub_T)) ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_T hm_bd_u,
            ae_restrict_mem measurableSet_Icc] with r hr hrm
          exact hr (γ r) (hstay r ⟨h1.trans hrm.1, hrm.2.trans_lt h2⟩)
  have hcauchy : Cauchy (Filter.map γ (𝓝[<] T)) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp
      (hprim_lim (Metric.ball_mem_nhds 0 hε))
    let s₀ := max t₁ (T - δ / 2)
    have hs₀_lt : s₀ < T := max_lt ht₁_T (by linarith)
    refine ⟨γ '' Ioo s₀ T, image_mem_map (Ioo_mem_nhdsLT hs₀_lt), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hm_nn : ∀ᵐ r ∂volume.restrict (Icc t₀ T), 0 ≤ m r :=
      hm_bd_u.mono fun r hr ↦ (norm_nonneg (fu r 0)).trans
        (hr 0 (by simpa only [norm_zero] using by linarith))
    have hbound_pair : ∀ u v : ℝ, u ∈ Ioo s₀ T → v ∈ Ioo s₀ T → u ≤ v → dist (γ u) (γ v) < ε := by
      intro u v hu hv huv
      rw [dist_comm, dist_eq_norm]
      have h1 := hcauchy_bound u v ((le_max_left _ _).trans hu.1.le) huv hv.2
      have h2 : ∫ r in u..v, m r ≤ ∫ r in u..T, m r := by
        have hi1 : IntervalIntegrable m volume u v :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
            (hm_int.mono_set (Icc_subset_Icc (ht₁_t₀.le.trans ((le_max_left _ _).trans hu.1.le))
              hv.2.le))
        have hi2 : IntervalIntegrable m volume v T :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hv.2.le).mpr
            (hm_int.mono_set (Icc_subset_Icc (ht₁_t₀.le.trans ((le_max_left _ _).trans hv.1.le))
              le_rfl))
        have hnn : 0 ≤ ∫ r in v..T, m r :=
          intervalIntegral.integral_nonneg_of_ae_restrict hv.2.le
            (ae_restrict_of_ae_restrict_of_subset
              (Icc_subset_Icc (ht₁_t₀.le.trans ((le_max_left _ _).trans hv.1.le)) le_rfl) hm_nn)
        linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hdu : dist u T < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu.2), neg_sub]
        linarith [(le_max_right _ _).trans_lt hu.1]
      have h3 : |∫ r in u..T, m r| < ε := by
        have := hδ_ball ⟨hdu, ⟨ht₁_t₀.le.trans ((le_max_left _ _).trans hu.1.le), hu.2.le⟩⟩
        simpa only [mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] using this
      exact (h1.trans h2).trans_lt (lt_of_abs_lt h3)
    rcases le_total s t with hst | hts
    · exact hbound_pair s t hs ht hst
    · rw [dist_comm]; exact hbound_pair t s ht hs hts
  obtain ⟨xT, hxT⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy
  have hcomp_esc := hex.2.2.2 T hmax ((fun s ↦ if s < T then γ s else xT) '' Icc t₁ T)
    (by
      have hcont_ext : ContinuousOn (fun s ↦ if s < T then γ s else xT) (Icc t₁ T) := by
        intro s hs
        by_cases hsT : s < T
        · have hsol := hex.2.2.1 ((s + T) / 2) (by linarith [ht₁_t₀, hs.1])
            (by rw [hmax]; exact EReal.coe_lt_coe (by linarith))
          have hce := hsol.2.1.continuousOn
          rw [uIcc_of_le (by linarith [ht₁_t₀, hs.1])] at hce
          have hloc : ContinuousWithinAt γ (Icc t₁ T) s :=
            (hce.mono (Icc_subset_Icc_left ht₁_t₀.le) s
              ⟨hs.1, by linarith⟩).mono_of_mem_nhdsWithin
              (Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith :
                s < (s + T) / 2))) fun r hr ↦ ⟨hr.1.1, hr.2.le⟩)
          exact hloc.congr_of_eventuallyEq
            (Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hsT))
              fun r hr ↦ by simp [show r < T from hr.2])
            (by simp [hsT])
        · have hse : s = T := le_antisymm hs.2 (not_lt.mp hsT)
          subst hse
          rw [ContinuousWithinAt, ite_eq_right (lt_irrefl s), Metric.tendsto_nhdsWithin_nhds]
          intro ε hε
          obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hxT ε hε
          refine ⟨ρ, hρ, fun r _ hdist ↦ ?_⟩
          by_cases hrT : r < s
          · simpa only [hrT, ↓reduceIte] using hρ_ball hrT hdist
          · simp [hrT, hε]
      exact isCompact_Icc.image_of_continuousOn hcont_ext)
    (hdom.symm ▸ subset_univ _)
  have hmem_ev : ∀ᶠ t in 𝓝[<] T, γ t ∈ (fun s ↦ if s < T then γ s else xT) '' Icc t₁ T := by
    filter_upwards [Ioo_mem_nhdsLT ht₁_T] with t ht
    exact ⟨t, ⟨ht.1.le, ht.2.le⟩, by simp [ht.2]⟩
  obtain ⟨t, hnot_in, hin⟩ := (hcomp_esc.and hmem_ev).exists
  exact hnot_in hin

omit [CompleteSpace E] in
/-- **Local openness of existence and Gronwall continuous dependence (`13.05`).**
Given a global `L¹`-Carathéodory controlled system (or any local tube where trajectories remain in
a box), if `(x₀, u)` is a reference pair on `[t₀, b]` and `y₀`, `v` are close in initial state and
control residual, the trajectory for `(y₀, v)` satisfies the sharp exponential Gronwall bound.
Adapted from [coddington1955] (differs from the autonomous continuous-field statement by giving
explicit control-residual dependence on arbitrary real Banach spaces). -/
@[main_result, cite coddington1955
  "Chapter 2, local continuous dependence on initial state and control" (relation := adapted)]
theorem local_control_to_state_continuous_dependence
    {t₀ b : ℝ} (htb : t₀ ≤ b) {k : ℝ → ℝ}
    (hk_int : IntegrableOn k (Icc t₀ b))
    (hk_nn : ∀ᵐ s ∂volume.restrict (Icc t₀ b), 0 ≤ k s)
    {x₀ y₀ : E} {u v : ℝ → U} {x y : ℝ → E}
    (hx_cont : ContinuousOn x (Icc t₀ b)) (hy_cont : ContinuousOn y (Icc t₀ b))
    (hf₁ : ODE.IsCaratheodoryLipschitzOn (fun s z ↦ S.f s z (u s)) t₀ b k)
    (hf₂_int : IntegrableOn (fun s ↦ S.f s (y s) (v s)) (Icc t₀ b))
    (hx_eq : ∀ t ∈ Icc t₀ b, x t = x₀ + ∫ s in t₀..t, S.f s (x s) (u s))
    (hy_eq : ∀ t ∈ Icc t₀ b, y t = y₀ + ∫ s in t₀..t, S.f s (y s) (v s))
    {t : ℝ} (ht : t ∈ Icc t₀ b) :
    ‖x t - y t‖ ≤
      (‖x₀ - y₀‖ + ∫ s in t₀..t, ‖S.f s (y s) (u s) - S.f s (y s) (v s)‖) *
        Real.exp (∫ s in t₀..t, k s) := by
  have _ := htb; have _ := hk_int; have _ := hk_nn
  have hxa : x t₀ = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hx_eq t₀ (left_mem_Icc.mpr htb)
  have hya : y t₀ = y₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hy_eq t₀ (left_mem_Icc.mpr htb)
  simpa only [hxa, hya] using ODE.norm_sub_le_of_eq_add_intervalIntegral
    (f₁ := fun s z ↦ S.f s z (u s)) (f₂ := fun s z ↦ S.f s z (v s)) hf₁ hx_cont hy_cont
    hf₂_int (fun r hr ↦ by rw [hxa]; exact hx_eq r hr)
    (fun r hr ↦ by rw [hya]; exact hy_eq r hr) t ht

end LocalControlledCaratheodorySystem

end LocalControlled

section FrechetDifferentiability

variable {E P U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace U]

/-- **Fréchet differentiability of the control-to-state map in the initial state (`13.05`).**
For any `ControlledCaratheodorySystem E U` on an arbitrary real Banach space `E`, fix an
admissible control `u` and reference initial state `x₀` with trajectory `x := S.state x₀ hu`.
Suppose `A : ℝ → (E →L[ℝ] E)` is a strongly measurable operator family with `‖A t‖ ≤ S.k t` a.e.
such that `f(t, ·, u(t))` satisfies a uniform first-order Taylor remainder bound around `x(t)`:
for every `ε > 0`, there exists `δ > 0` such that whenever `‖h‖ ≤ δ`,
`‖f(t, x(t) + h, u(t)) - f(t, x(t), u(t)) - A(t) h‖ ≤ ε * S.k(t) * ‖h‖` a.e. on `[S.a, S.b]`.
Then the linear map `h₀ ↦ ξ_{h₀}(t)` solving the linearized variational ODE
`ξ'(t) = A(t) ξ(t)`, `ξ(a) = h₀`, is the exact Fréchet derivative of `y₀ ↦ S.state y₀ hu t` at
`x₀`.
Adapted from [sontag1998] (differs from the finite-dimensional `C¹` statement by covering
`L¹`-Carathéodory systems on arbitrary real Banach spaces). -/
@[main_result, cite sontag1998
  "Chapter 2, Frechet differentiability of the control-to-state flow in initial state"
  (relation := adapted)]
theorem control_to_state_has_fderiv_at_initial
    (S : ControlledCaratheodorySystem E U) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u) (x₀ : E)
    (A : ℝ → E →L[ℝ] E)
    (hA_meas : ∀ z : E, AEStronglyMeasurable (fun s ↦ A s z) (volume.restrict (Icc S.a S.b)))
    (hA_norm : ∀ᵐ s ∂volume.restrict (Icc S.a S.b), ‖A s‖ ≤ S.k s)
    (htaylor : ∀ ε > 0, ∃ δ > 0, ∀ᵐ s ∂volume.restrict (Icc S.a S.b), ∀ h : E, ‖h‖ ≤ δ →
      ‖S.f s (S.state x₀ hu s + h) (u s) - S.f s (S.state x₀ hu s) (u s) - A s h‖ ≤
        ε * S.k s * ‖h‖)
    {t : ℝ} (ht : t ∈ Icc S.a S.b) :
    let hlin : ODE.IsCaratheodoryLipschitzOn (fun s z ↦ A s z) S.a S.b S.k :=
      ⟨S.hab, S.hk_int, S.hk_nn, hA_meas, by
        simpa only [map_zero] using (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : E)) _),
        by
          filter_upwards [hA_norm] with s hs y z
          rw [← map_sub]
          exact (A s).le_opNorm (y - z) |>.trans
            (mul_le_mul_of_nonneg_right hs (norm_nonneg _))⟩
    ∃ L : E →L[ℝ] E,
      (∀ h₀ : E, L h₀ = hlin.forwardSol h₀ t) ∧
      HasFDerivAt (fun y₀ : E ↦ S.state y₀ hu t) L x₀ := by
  intro hlin
  set K : ℝ := ∫ s in S.a..S.b, S.k s
  have hK_nn : 0 ≤ K := intervalIntegral.integral_nonneg_of_ae_restrict S.hab S.hk_nn
  have hlin_lin : ∀ c₁ c₂ : ℝ, ∀ h₁ h₂ : E,
      EqOn (hlin.forwardSol (c₁ • h₁ + c₂ • h₂))
        (fun r ↦ c₁ • hlin.forwardSol h₁ r + c₂ • hlin.forwardSol h₂ r) (Icc S.a S.b) := by
    intro c₁ c₂ h₁ h₂
    symm
    refine hlin.eqOn_forwardSol_of_eq_add_intervalIntegral
      (((hlin.continuousOn_forwardSol h₁).const_smul c₁).add
        ((hlin.continuousOn_forwardSol h₂).const_smul c₂)) fun r hr ↦ ?_
    have hi1 : IntervalIntegrable (fun s ↦ A s (hlin.forwardSol h₁ s)) volume S.a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((hlin.integrableOn_comp (hlin.continuousOn_forwardSol h₁)).mono_set
          (Icc_subset_Icc_right hr.2))
    have hi2 : IntervalIntegrable (fun s ↦ A s (hlin.forwardSol h₂ s)) volume S.a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((hlin.integrableOn_comp (hlin.continuousOn_forwardSol h₂)).mono_set
          (Icc_subset_Icc_right hr.2))
    have hcong : (∫ s in S.a..r,
        A s (c₁ • hlin.forwardSol h₁ s + c₂ • hlin.forwardSol h₂ s)) =
        ∫ s in S.a..r, (c₁ • A s (hlin.forwardSol h₁ s) + c₂ • A s (hlin.forwardSol h₂ s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by simp only [map_add, map_smul]
    rw [show c₁ • hlin.forwardSol h₁ r + c₂ • hlin.forwardSol h₂ r =
      (c₁ • h₁ + c₂ • h₂) + ∫ s in S.a..r,
        A s (c₁ • hlin.forwardSol h₁ s + c₂ • hlin.forwardSol h₂ s) from by
      rw [hcong, intervalIntegral.integral_add
          (f := fun s ↦ c₁ • A s (hlin.forwardSol h₁ s))
          (g := fun s ↦ c₂ • A s (hlin.forwardSol h₂ s)) (hi1.smul c₁) (hi2.smul c₂),
        intervalIntegral.integral_smul, intervalIntegral.integral_smul,
        hlin.forwardSol_eq_add_intervalIntegral h₁ r hr,
        hlin.forwardSol_eq_add_intervalIntegral h₂ r hr]
      module]
  have hlin_bound : ∀ h₀ : E, ‖hlin.forwardSol h₀ t‖ ≤ Real.exp K * ‖h₀‖ := by
    intro h₀
    have h0 : hlin.forwardSol 0 t = 0 := by
      have := (ODE.IsCaratheodoryLipschitzOn.eqOn_forwardSol_of_eq_add_intervalIntegral
        (f := fun s z ↦ A s z) hlin (x := fun _ ↦ (0 : E)) (x₀ := (0 : E))
        continuousOn_const fun r _ ↦ by
          simp only [map_zero, intervalIntegral.integral_zero, add_zero]) ht
      exact this.symm
    have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral hlin (hlin.continuousOn_forwardSol h₀)
      (hlin.continuousOn_forwardSol 0)
      (hlin.integrableOn_comp (hlin.continuousOn_forwardSol 0))
      (fun r hr ↦ by rw [hlin.forwardSol_initial]
                     exact hlin.forwardSol_eq_add_intervalIntegral h₀ r hr)
      (fun r hr ↦ by rw [hlin.forwardSol_initial]
                     exact hlin.forwardSol_eq_add_intervalIntegral 0 r hr)
      t ht
    simp only [hlin.forwardSol_initial, h0, sub_self, norm_zero,
      intervalIntegral.integral_zero, add_zero, sub_zero] at hgr
    have hle : ∫ s in S.a..t, S.k s ≤ K := by
      have hi1 : IntervalIntegrable S.k volume S.a t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (S.hk_int.mono_set (Icc_subset_Icc_right ht.2))
      have hi2 : IntervalIntegrable S.k volume t S.b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
          (S.hk_int.mono_set (Icc_subset_Icc_left ht.1))
      have hnn : 0 ≤ ∫ s in t..S.b, S.k s :=
        intervalIntegral.integral_nonneg_of_ae_restrict ht.2
          (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht.1) S.hk_nn)
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    calc ‖hlin.forwardSol h₀ t‖
        ≤ ‖h₀‖ * Real.exp (∫ s in S.a..t, S.k s) := hgr
      _ ≤ ‖h₀‖ * Real.exp K := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (norm_nonneg _)
      _ = Real.exp K * ‖h₀‖ := mul_comm _ _
  let L : E →L[ℝ] E := LinearMap.mkContinuous
    { toFun := fun h₀ ↦ hlin.forwardSol h₀ t
      map_add' := fun h₁ h₂ ↦ by
        simpa only [one_smul] using hlin_lin 1 1 h₁ h₂ ht
      map_smul' := fun c h₁ ↦ by
        simpa only [zero_smul, add_zero, RingHom.id_apply] using hlin_lin c 0 h₁ 0 ht }
    (Real.exp K) hlin_bound
  refine ⟨L, fun _ ↦ rfl, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let C := K * Real.exp (2 * K)
  have hC_pos : 0 < C + 1 := by positivity
  obtain ⟨δ, hδ, hδ_tay⟩ := htaylor (ε / (C + 1)) (div_pos hε hC_pos)
  let δ₀ := δ / Real.exp K
  have hδ₀_pos : 0 < δ₀ := div_pos hδ (Real.exp_pos K)
  filter_upwards [Metric.closedBall_mem_nhds (0 : E) hδ₀_pos] with h hh
  have hh_norm : ‖h‖ ≤ δ₀ := by simpa only [mem_closedBall, dist_zero_right] using hh
  -- Uniform Gronwall bound on `‖S.state (x₀ + h) hu s - S.state x₀ hu s‖ ≤ exp K * ‖h‖ ≤ δ`.
  have hdiff_le : ∀ s ∈ Icc S.a S.b, ‖S.state (x₀ + h) hu s - S.state x₀ hu s‖ ≤ δ := by
    intro s hs
    have hgr := S.controlToState_norm_sub_le (x₀ + h) x₀ hu hu hs
    simp only [add_sub_cancel_left, sub_self, norm_zero, intervalIntegral.integral_zero,
      add_zero] at hgr
    have hle : ∫ r in S.a..s, S.k r ≤ K := by
      have hi1 : IntervalIntegrable S.k volume S.a s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
          (S.hk_int.mono_set (Icc_subset_Icc_right hs.2))
      have hi2 : IntervalIntegrable S.k volume s S.b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
          (S.hk_int.mono_set (Icc_subset_Icc_left hs.1))
      have hnn : 0 ≤ ∫ r in s..S.b, S.k r :=
        intervalIntegral.integral_nonneg_of_ae_restrict hs.2
          (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hs.1) S.hk_nn)
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    calc ‖S.state (x₀ + h) hu s - S.state x₀ hu s‖
        ≤ ‖h‖ * Real.exp (∫ r in S.a..s, S.k r) := hgr
      _ ≤ δ₀ * Real.exp K := mul_le_mul hh_norm (Real.exp_le_exp.mpr hle)
            (Real.exp_pos _).le hδ₀_pos.le
      _ = δ := div_mul_cancel₀ δ (Real.exp_pos K).ne'
  have hdiff_K : ∀ s ∈ Icc S.a S.b,
      ‖S.state (x₀ + h) hu s - S.state x₀ hu s‖ ≤ Real.exp K * ‖h‖ := by
    intro s hs
    have hgr := S.controlToState_norm_sub_le (x₀ + h) x₀ hu hu hs
    simp only [add_sub_cancel_left, sub_self, norm_zero, intervalIntegral.integral_zero,
      add_zero] at hgr
    have hle : ∫ r in S.a..s, S.k r ≤ K := by
      have hi1 : IntervalIntegrable S.k volume S.a s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
          (S.hk_int.mono_set (Icc_subset_Icc_right hs.2))
      have hi2 : IntervalIntegrable S.k volume s S.b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
          (S.hk_int.mono_set (Icc_subset_Icc_left hs.1))
      have hnn : 0 ≤ ∫ r in s..S.b, S.k r :=
        intervalIntegral.integral_nonneg_of_ae_restrict hs.2
          (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hs.1) S.hk_nn)
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    calc ‖S.state (x₀ + h) hu s - S.state x₀ hu s‖
        ≤ ‖h‖ * Real.exp (∫ r in S.a..s, S.k r) := hgr
      _ ≤ ‖h‖ * Real.exp K := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (norm_nonneg _)
      _ = Real.exp K * ‖h‖ := mul_comm _ _
  -- Apply `ODE.norm_sub_le_of_eq_add_intervalIntegral` to `z := state(x₀+h) - state(x₀)` vs `ξ_h`!
  let z : ℝ → E := fun s ↦ S.state (x₀ + h) hu s - S.state x₀ hu s
  let ξ : ℝ → E := hlin.forwardSol h
  let f₂ : ℝ → E → E := fun s y ↦
    S.f s (S.state x₀ hu s + y) (u s) - S.f s (S.state x₀ hu s) (u s)
  have hf₂_int : IntegrableOn (fun s ↦ f₂ s (z s)) (Icc S.a S.b) := by
    have hi1 := (S.isCaratheodoryLipschitzOn hu).integrableOn_comp
      (S.continuousOn_state (x₀ + h) hu)
    have hi2 := (S.isCaratheodoryLipschitzOn hu).integrableOn_comp
      (S.continuousOn_state x₀ hu)
    exact (hi1.sub hi2).congr_fun (fun s _ ↦ by
      simp only [Pi.sub_apply, f₂, z, add_sub_cancel]) measurableSet_Icc
  have hξ_eq : ∀ r ∈ Icc S.a S.b, ξ r = ξ S.a + ∫ s in S.a..r, A s (ξ s) := fun r hr ↦ by
    dsimp only [ξ]; rw [hlin.forwardSol_initial]
    exact hlin.forwardSol_eq_add_intervalIntegral h r hr
  have hz_eq : ∀ r ∈ Icc S.a S.b, z r = z S.a + ∫ s in S.a..r, f₂ s (z s) := fun r hr ↦ by
    have hi1 : IntervalIntegrable (fun s ↦ S.f s (S.state (x₀ + h) hu s) (u s)) volume S.a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (((S.isCaratheodoryLipschitzOn hu).integrableOn_comp
          (S.continuousOn_state (x₀ + h) hu)).mono_set (Icc_subset_Icc_right hr.2))
    have hi2 : IntervalIntegrable (fun s ↦ S.f s (S.state x₀ hu s) (u s)) volume S.a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (((S.isCaratheodoryLipschitzOn hu).integrableOn_comp
          (S.continuousOn_state x₀ hu)).mono_set (Icc_subset_Icc_right hr.2))
    have hsub := intervalIntegral.integral_sub hi1 hi2
    have hcong : (∫ s in S.a..r, f₂ s (z s)) =
        ∫ s in S.a..r, (S.f s (S.state (x₀ + h) hu s) (u s) - S.f s (S.state x₀ hu s) (u s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by simp only [f₂, z, add_sub_cancel]
    rw [hcong, hsub]
    dsimp only [z]
    rw [S.state_initial (x₀ + h) hu, S.state_initial x₀ hu,
      S.state_eq_add_intervalIntegral (x₀ + h) hu hr,
      S.state_eq_add_intervalIntegral x₀ hu hr]
    abel
  have hgr_err := ODE.norm_sub_le_of_eq_add_intervalIntegral hlin (hlin.continuousOn_forwardSol h)
    ((S.continuousOn_state (x₀ + h) hu).sub (S.continuousOn_state x₀ hu)) hf₂_int hξ_eq hz_eq t ht
  have hinit_eq : hlin.forwardSol h S.a = (S.state (x₀ + h) hu - S.state x₀ hu) S.a := by
    simp only [Pi.sub_apply, hlin.forwardSol_initial, S.state_initial, add_sub_cancel_left]
  rw [hinit_eq, sub_self, norm_zero, zero_add] at hgr_err
  have hrem_int : (∫ s in S.a..t, ‖A s (z s) - f₂ s (z s)‖) ≤
      (ε / (C + 1)) * (Real.exp K * ‖h‖) * K := by
    have hA_z_int : IntegrableOn (fun s ↦ A s (z s)) (Icc S.a S.b) :=
      hlin.integrableOn_comp ((S.continuousOn_state (x₀ + h) hu).sub (S.continuousOn_state x₀ hu))
    calc (∫ s in S.a..t, ‖A s (z s) - f₂ s (z s)‖)
        ≤ ∫ s in S.a..t, (ε / (C + 1)) * S.k s * (Real.exp K * ‖h‖) := by
          refine intervalIntegral.integral_mono_ae_restrict ht.1
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              ((hA_z_int.mono_set (Icc_subset_Icc_right ht.2)).sub
                (hf₂_int.mono_set (Icc_subset_Icc_right ht.2))).norm)
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              (((S.hk_int.mono_set (Icc_subset_Icc_right ht.2)).const_mul _).mul_const _)) ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hδ_tay,
            ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) S.hk_nn,
            ae_restrict_mem measurableSet_Icc] with s hts hks hsm
          have hsm_ab : s ∈ Icc S.a S.b := ⟨hsm.1, hsm.2.trans ht.2⟩
          rw [norm_sub_rev]
          calc ‖f₂ s (z s) - A s (z s)‖
              ≤ (ε / (C + 1)) * S.k s * ‖z s‖ := hts (z s) (hdiff_le s hsm_ab)
            _ ≤ (ε / (C + 1)) * S.k s * (Real.exp K * ‖h‖) :=
                mul_le_mul_of_nonneg_left (hdiff_K s hsm_ab)
                  (mul_nonneg (div_pos hε hC_pos).le hks)
      _ = (ε / (C + 1)) * (Real.exp K * ‖h‖) * ∫ s in S.a..t, S.k s := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]; ring
      _ ≤ (ε / (C + 1)) * (Real.exp K * ‖h‖) * K := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hi1 : IntervalIntegrable S.k volume S.a t :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              (S.hk_int.mono_set (Icc_subset_Icc_right ht.2))
          have hi2 : IntervalIntegrable S.k volume t S.b :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
              (S.hk_int.mono_set (Icc_subset_Icc_left ht.1))
          have hnn : 0 ≤ ∫ s in t..S.b, S.k s :=
            intervalIntegral.integral_nonneg_of_ae_restrict ht.2
              (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht.1) S.hk_nn)
          linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hexp_le : Real.exp (∫ s in S.a..t, S.k s) ≤ Real.exp K := by
    refine Real.exp_le_exp.mpr ?_
    have hi1 : IntervalIntegrable S.k volume S.a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (S.hk_int.mono_set (Icc_subset_Icc_right ht.2))
    have hi2 : IntervalIntegrable S.k volume t S.b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (S.hk_int.mono_set (Icc_subset_Icc_left ht.1))
    have hnn : 0 ≤ ∫ s in t..S.b, S.k s :=
      intervalIntegral.integral_nonneg_of_ae_restrict ht.2
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht.1) S.hk_nn)
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  change ‖z t - ξ t‖ ≤ ε * ‖h‖
  rw [norm_sub_rev]
  calc ‖ξ t - z t‖
      ≤ (∫ s in S.a..t, ‖A s (z s) - f₂ s (z s)‖) * Real.exp (∫ s in S.a..t, S.k s) := hgr_err
    _ ≤ ((ε / (C + 1)) * (Real.exp K * ‖h‖) * K) * Real.exp K :=
        mul_le_mul hrem_int hexp_le (Real.exp_pos _).le (by positivity)
    _ = ε * (C / (C + 1)) * ‖h‖ := by
        dsimp only [C]
        rw [show Real.exp (2 * K) = Real.exp K * Real.exp K by
          rw [two_mul, Real.exp_add]]
        ring
    _ ≤ ε * 1 * ‖h‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((div_le_one hC_pos).mpr (by linarith)) hε.le)
        (norm_nonneg _)
    _ = ε * ‖h‖ := by ring

/-- **Joint Fréchet differentiability of parameterized control-to-state operators (`13.05`).**
For any real Banach state space `E` and real Banach control-parameter space `P` (covering
finite-dimensional parameters, `L^∞`, and continuous open-loop controls simultaneously), consider
a family of Carathéodory-Lipschitz vector fields `F(s, x, p)` with uniform `L¹` Lipschitz modulus
`k` in `(x, p)`. If `F(s, ·, ·)` admits a uniform first-order Taylor expansion with operator
`(A s, B s)` along the reference trajectory `x := state(x₀, p₀)`, then `(x₀, p) ↦ state(x₀, p) t`
is jointly Fréchet differentiable at `(x₀, p₀)`, with derivative given by the unique solution of
the affine variational ODE `ξ' = A(s) ξ + B(s) δp`, `ξ(a) = δx₀`.
Adapted from [sontag1998] (differs from the finite-dimensional statement by handling arbitrary
Banach state spaces `E` and Banach parameter spaces `P`). -/
@[main_result, cite sontag1998
  "Chapter 2, joint Frechet differentiability of control-to-state map in state and control"
  (relation := adapted)]
theorem control_to_state_has_fderiv_at_param
    {a b : ℝ} (hab : a ≤ b) {k : ℝ → ℝ}
    (hk_int : IntegrableOn k (Icc a b))
    (hk_nn : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ k s)
    (F : ℝ → E → P → E)
    (hF_car : ∀ p : P, ODE.IsCaratheodoryLipschitzOn (fun s x ↦ F s x p) a b k)
    (hF_lip_p : ∀ᵐ s ∂volume.restrict (Icc a b), ∀ x : E, ∀ p₁ p₂ : P,
      ‖F s x p₁ - F s x p₂‖ ≤ k s * ‖p₁ - p₂‖)
    (x₀ : E) (p₀ : P)
    (A : ℝ → E →L[ℝ] E) (B : ℝ → P →L[ℝ] E)
    (hA_meas : ∀ z : E, AEStronglyMeasurable (fun s ↦ A s z) (volume.restrict (Icc a b)))
    (hB_meas : ∀ q : P, AEStronglyMeasurable (fun s ↦ B s q) (volume.restrict (Icc a b)))
    (hA_norm : ∀ᵐ s ∂volume.restrict (Icc a b), ‖A s‖ ≤ k s)
    (hB_norm : ∀ᵐ s ∂volume.restrict (Icc a b), ‖B s‖ ≤ k s)
    (htaylor : ∀ ε > 0, ∃ δ > 0, ∀ᵐ s ∂volume.restrict (Icc a b), ∀ h : E, ∀ q : P,
      ‖h‖ ≤ δ → ‖q‖ ≤ δ →
      let x := (hF_car p₀).forwardSol x₀ s
      ‖F s (x + h) (p₀ + q) - F s x p₀ - (A s h + B s q)‖ ≤
        ε * k s * (‖h‖ + ‖q‖))
    {t : ℝ} (ht : t ∈ Icc a b) :
    let hlin (q : P) : ODE.IsCaratheodoryLipschitzOn (fun s z ↦ A s z + B s q) a b k :=
      ⟨hab, hk_int, hk_nn, fun z ↦ (hA_meas z).add (hB_meas q),
        (by
          have hsub : IntegrableOn (fun s ↦ B s q) (Icc a b) volume :=
            (hk_int.mul_const ‖q‖).mono' (hB_meas q)
              (hB_norm.mono fun s hs ↦ ((B s).le_opNorm q).trans
                (mul_le_mul_of_nonneg_right hs (norm_nonneg q)))
          exact hsub.congr_fun (fun s _ ↦ by simp only [map_zero, zero_add]) measurableSet_Icc),
        by filter_upwards [hA_norm] with s hs y z
           rw [add_sub_add_right_eq_sub, ← map_sub]
           exact ((A s).le_opNorm (y - z)).trans
             (mul_le_mul_of_nonneg_right hs (norm_nonneg _))⟩
    ∃ L : E × P →L[ℝ] E,
      (∀ hp : E × P, L hp = (hlin hp.2).forwardSol hp.1 t) ∧
      HasFDerivAt (fun xp : E × P ↦ (hF_car xp.2).forwardSol xp.1 t) L (x₀, p₀) := by
  intro hlin
  set K : ℝ := ∫ s in a..b, k s
  have hK_nn : 0 ≤ K := intervalIntegral.integral_nonneg_of_ae_restrict hab hk_nn
  have hK_mono : ∀ r ∈ Icc a b, ∫ s in a..r, k s ≤ K := fun r hr ↦ by
    have hi1 : IntervalIntegrable k volume a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hk_int.mono_set (Icc_subset_Icc_right hr.2))
    have hi2 : IntervalIntegrable k volume r b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
        (hk_int.mono_set (Icc_subset_Icc_left hr.1))
    have hnn : 0 ≤ ∫ s in r..b, k s :=
      intervalIntegral.integral_nonneg_of_ae_restrict hr.2
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hr.1) hk_nn)
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hlin_lin : ∀ c₁ c₂ : ℝ, ∀ hp₁ hp₂ : E × P,
      EqOn ((hlin (c₁ • hp₁.2 + c₂ • hp₂.2)).forwardSol (c₁ • hp₁.1 + c₂ • hp₂.1))
        (fun r ↦ c₁ • (hlin hp₁.2).forwardSol hp₁.1 r +
          c₂ • (hlin hp₂.2).forwardSol hp₂.1 r) (Icc a b) := by
    intro c₁ c₂ hp₁ hp₂
    symm
    refine (hlin (c₁ • hp₁.2 + c₂ • hp₂.2)).eqOn_forwardSol_of_eq_add_intervalIntegral
      ((((hlin hp₁.2).continuousOn_forwardSol hp₁.1).const_smul c₁).add
        (((hlin hp₂.2).continuousOn_forwardSol hp₂.1).const_smul c₂)) fun r hr ↦ ?_
    have hi1 : IntervalIntegrable
        (fun s ↦ A s ((hlin hp₁.2).forwardSol hp₁.1 s) + B s hp₁.2) volume a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (((hlin hp₁.2).integrableOn_comp ((hlin hp₁.2).continuousOn_forwardSol hp₁.1)).mono_set
          (Icc_subset_Icc_right hr.2))
    have hi2 : IntervalIntegrable
        (fun s ↦ A s ((hlin hp₂.2).forwardSol hp₂.1 s) + B s hp₂.2) volume a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (((hlin hp₂.2).integrableOn_comp ((hlin hp₂.2).continuousOn_forwardSol hp₂.1)).mono_set
          (Icc_subset_Icc_right hr.2))
    have heq_int : (∫ s in a..r,
        (A s (c₁ • (hlin hp₁.2).forwardSol hp₁.1 s + c₂ • (hlin hp₂.2).forwardSol hp₂.1 s) +
          B s (c₁ • hp₁.2 + c₂ • hp₂.2))) =
        ∫ s in a..r,
          (c₁ • (A s ((hlin hp₁.2).forwardSol hp₁.1 s) + B s hp₁.2) +
            c₂ • (A s ((hlin hp₂.2).forwardSol hp₂.1 s) + B s hp₂.2)) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        simp only [map_add, map_smul]; module
    rw [heq_int, intervalIntegral.integral_add
        (f := fun s ↦ c₁ • (A s ((hlin hp₁.2).forwardSol hp₁.1 s) + B s hp₁.2))
        (g := fun s ↦ c₂ • (A s ((hlin hp₂.2).forwardSol hp₂.1 s) + B s hp₂.2))
        (hi1.smul c₁) (hi2.smul c₂),
      intervalIntegral.integral_smul, intervalIntegral.integral_smul,
      (hlin hp₁.2).forwardSol_eq_add_intervalIntegral hp₁.1 r hr,
      (hlin hp₂.2).forwardSol_eq_add_intervalIntegral hp₂.1 r hr]
    module
  have hlin_bound : ∀ hp : E × P,
      ‖(hlin hp.2).forwardSol hp.1 t‖ ≤ ((1 + K) * Real.exp K) * ‖hp‖ := by
    intro hp
    have h0 : (hlin 0).forwardSol 0 t = 0 :=
      ((hlin 0).eqOn_forwardSol_of_eq_add_intervalIntegral (x := fun _ ↦ (0 : E))
        continuousOn_const fun r _ ↦ by
          simp only [map_zero, add_zero, intervalIntegral.integral_zero]) ht |>.symm
    have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
      (f₁ := fun s z ↦ A s z + B s hp.2) (f₂ := fun s z ↦ A s z + B s 0) (hlin hp.2)
      ((hlin hp.2).continuousOn_forwardSol hp.1) ((hlin 0).continuousOn_forwardSol 0)
      ((hlin 0).integrableOn_comp ((hlin 0).continuousOn_forwardSol 0))
      (fun r hr ↦ by rw [(hlin hp.2).forwardSol_initial]
                     exact (hlin hp.2).forwardSol_eq_add_intervalIntegral hp.1 r hr)
      (fun r hr ↦ by rw [(hlin 0).forwardSol_initial]
                     exact (hlin 0).forwardSol_eq_add_intervalIntegral 0 r hr)
      t ht
    have hgr : ‖(hlin hp.2).forwardSol hp.1 t‖ ≤
        (‖hp.1‖ + ∫ s in a..t, ‖B s hp.2‖) * Real.exp (∫ s in a..t, k s) := by
      have h0t : (hlin 0).forwardSol 0 t = 0 := h0
      rw [← sub_zero ((hlin hp.2).forwardSol hp.1 t), ← h0t]
      convert hgr using 2
      rw [(hlin hp.2).forwardSol_initial, (hlin 0).forwardSol_initial, sub_zero]
      simp only [add_sub_add_left_eq_sub, map_zero, sub_zero]
    have hB_int : (∫ s in a..t, ‖B s hp.2‖) ≤ K * ‖hp.2‖ := by
      calc (∫ s in a..t, ‖B s hp.2‖)
          ≤ ∫ s in a..t, k s * ‖hp.2‖ := by
            refine intervalIntegral.integral_mono_ae_restrict ht.1
              ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
                (((hk_int.mono_set (Icc_subset_Icc_right ht.2)).mul_const ‖hp.2‖).mono'
                  ((hB_meas hp.2).mono_measure
                    (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl))
                  ((ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hB_norm).mono
                    fun s hs ↦ ((B s).le_opNorm hp.2).trans
                      (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))).norm)
              ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
                ((hk_int.mono_set (Icc_subset_Icc_right ht.2)).mul_const ‖hp.2‖)) ?_
            filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2)
              hB_norm] with s hs
            exact ((B s).le_opNorm hp.2).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
        _ = (∫ s in a..t, k s) * ‖hp.2‖ := intervalIntegral.integral_mul_const _ _
        _ ≤ K * ‖hp.2‖ := mul_le_mul_of_nonneg_right (hK_mono t ht) (norm_nonneg _)
    calc ‖(hlin hp.2).forwardSol hp.1 t‖
        ≤ (‖hp.1‖ + ∫ s in a..t, ‖B s hp.2‖) * Real.exp (∫ s in a..t, k s) := hgr
      _ ≤ (‖hp‖ + K * ‖hp‖) * Real.exp K := mul_le_mul
            (add_le_add (norm_fst_le hp) (hB_int.trans
              (mul_le_mul_of_nonneg_left (norm_snd_le hp) hK_nn)))
            (Real.exp_le_exp.mpr (hK_mono t ht)) (Real.exp_pos _).le (by positivity)
      _ = ((1 + K) * Real.exp K) * ‖hp‖ := by ring
  let L : E × P →L[ℝ] E := LinearMap.mkContinuous
    { toFun := fun hp ↦ (hlin hp.2).forwardSol hp.1 t
      map_add' := fun hp₁ hp₂ ↦ by
        have := hlin_lin 1 1 hp₁ hp₂ ht
        simpa only [one_smul, Prod.fst_add, Prod.snd_add] using this
      map_smul' := fun c hp₁ ↦ by
        have := hlin_lin c 0 hp₁ 0 ht
        simpa only [zero_smul, add_zero, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero,
          Prod.snd_zero, RingHom.id_apply] using this }
    ((1 + K) * Real.exp K) hlin_bound
  refine ⟨L, fun _ ↦ rfl, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  set M : ℝ := (1 + K) * Real.exp K
  have hM_ge : 1 ≤ M := by
    have : 1 ≤ 1 + K := by linarith
    have : 1 ≤ Real.exp K := Real.one_le_exp hK_nn
    nlinarith
  set C : ℝ := K * (M + 1) * Real.exp K
  have hC_pos : 0 < C + 1 := by positivity
  obtain ⟨δ, hδ, hδ_tay⟩ := htaylor (ε / (C + 1)) (div_pos hε hC_pos)
  let δ₀ : ℝ := δ / M
  have hδ₀_pos : 0 < δ₀ := div_pos hδ (by linarith)
  filter_upwards [Metric.closedBall_mem_nhds (0 : E × P) hδ₀_pos] with hq hhq
  have hhq_norm : ‖hq‖ ≤ δ₀ := by simpa only [mem_closedBall, dist_zero_right] using hhq
  have hq_le : ‖hq.2‖ ≤ δ :=
    (norm_snd_le hq).trans (hhq_norm.trans (div_le_self hδ.le hM_ge))
  have hdiff_M : ∀ s ∈ Icc a b,
      ‖(hF_car (p₀ + hq.2)).forwardSol (x₀ + hq.1) s - (hF_car p₀).forwardSol x₀ s‖ ≤
        M * ‖hq‖ := by
    intro s hs
    have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
      (f₁ := fun s z ↦ F s z (p₀ + hq.2)) (f₂ := fun s z ↦ F s z p₀) (hF_car (p₀ + hq.2))
      ((hF_car (p₀ + hq.2)).continuousOn_forwardSol (x₀ + hq.1))
      ((hF_car p₀).continuousOn_forwardSol x₀)
      ((hF_car p₀).integrableOn_comp ((hF_car p₀).continuousOn_forwardSol x₀))
      (fun r hr ↦ by rw [(hF_car (p₀ + hq.2)).forwardSol_initial]
                     exact (hF_car (p₀ + hq.2)).forwardSol_eq_add_intervalIntegral _ r hr)
      (fun r hr ↦ by rw [(hF_car p₀).forwardSol_initial]
                     exact (hF_car p₀).forwardSol_eq_add_intervalIntegral _ r hr)
      s hs
    simp only [(hF_car _).forwardSol_initial, add_sub_cancel_left] at hgr
    have hres_le : (∫ r in a..s,
        ‖F r ((hF_car p₀).forwardSol x₀ r) (p₀ + hq.2) -
          F r ((hF_car p₀).forwardSol x₀ r) p₀‖) ≤ K * ‖hq.2‖ := by
      have hi1 := (hF_car (p₀ + hq.2)).integrableOn_comp ((hF_car p₀).continuousOn_forwardSol x₀)
      have hi2 := (hF_car p₀).integrableOn_comp ((hF_car p₀).continuousOn_forwardSol x₀)
      calc _ ≤ ∫ r in a..s, k r * ‖hq.2‖ := by
            refine intervalIntegral.integral_mono_ae_restrict hs.1
              ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
                ((hi1.mono_set (Icc_subset_Icc_right hs.2)).sub
                  (hi2.mono_set (Icc_subset_Icc_right hs.2))).norm)
              ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
                ((hk_int.mono_set (Icc_subset_Icc_right hs.2)).mul_const ‖hq.2‖)) ?_
            filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2)
              hF_lip_p] with r hr
            simpa only [add_sub_cancel_left] using hr ((hF_car p₀).forwardSol x₀ r) (p₀ + hq.2) p₀
        _ = (∫ r in a..s, k r) * ‖hq.2‖ := intervalIntegral.integral_mul_const _ _
        _ ≤ K * ‖hq.2‖ := mul_le_mul_of_nonneg_right (hK_mono s hs) (norm_nonneg _)
    calc _ ≤ (‖hq.1‖ + ∫ r in a..s,
            ‖F r ((hF_car p₀).forwardSol x₀ r) (p₀ + hq.2) -
              F r ((hF_car p₀).forwardSol x₀ r) p₀‖) * Real.exp (∫ r in a..s, k r) := hgr
      _ ≤ (‖hq‖ + K * ‖hq‖) * Real.exp K := mul_le_mul
            (add_le_add (norm_fst_le hq) (hres_le.trans
              (mul_le_mul_of_nonneg_left (norm_snd_le hq) hK_nn)))
            (Real.exp_le_exp.mpr (hK_mono s hs)) (Real.exp_pos _).le (by positivity)
      _ = M * ‖hq‖ := by dsimp only [M]; ring
  have hdiff_δ : ∀ s ∈ Icc a b,
      ‖(hF_car (p₀ + hq.2)).forwardSol (x₀ + hq.1) s - (hF_car p₀).forwardSol x₀ s‖ ≤ δ :=
    fun s hs ↦ (hdiff_M s hs).trans (by
      calc M * ‖hq‖ ≤ M * δ₀ := mul_le_mul_of_nonneg_left hhq_norm (by linarith)
        _ = δ := mul_div_cancel₀ δ (by linarith))
  let z : ℝ → E := fun s ↦
    (hF_car (p₀ + hq.2)).forwardSol (x₀ + hq.1) s - (hF_car p₀).forwardSol x₀ s
  let ξ : ℝ → E := (hlin hq.2).forwardSol hq.1
  let f₂ : ℝ → E → E := fun s y ↦
    F s ((hF_car p₀).forwardSol x₀ s + y) (p₀ + hq.2) - F s ((hF_car p₀).forwardSol x₀ s) p₀
  have hf₂_int : IntegrableOn (fun s ↦ f₂ s (z s)) (Icc a b) := by
    have hi1 := (hF_car (p₀ + hq.2)).integrableOn_comp
      ((hF_car (p₀ + hq.2)).continuousOn_forwardSol (x₀ + hq.1))
    have hi2 := (hF_car p₀).integrableOn_comp ((hF_car p₀).continuousOn_forwardSol x₀)
    exact (hi1.sub hi2).congr_fun (fun s _ ↦ by
      simp only [Pi.sub_apply, f₂, z, add_sub_cancel]) measurableSet_Icc
  have hgr_err := ODE.norm_sub_le_of_eq_add_intervalIntegral (hlin hq.2)
    ((hlin hq.2).continuousOn_forwardSol hq.1)
    (((hF_car (p₀ + hq.2)).continuousOn_forwardSol (x₀ + hq.1)).sub
      ((hF_car p₀).continuousOn_forwardSol x₀))
    hf₂_int
    (fun r hr ↦ by rw [(hlin hq.2).forwardSol_initial]
                   exact (hlin hq.2).forwardSol_eq_add_intervalIntegral hq.1 r hr)
    (fun r hr ↦ by
      have hi1 : IntervalIntegrable
          (fun s ↦ F s ((hF_car (p₀ + hq.2)).forwardSol (x₀ + hq.1) s) (p₀ + hq.2)) volume a r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (((hF_car (p₀ + hq.2)).integrableOn_comp
            ((hF_car (p₀ + hq.2)).continuousOn_forwardSol (x₀ + hq.1))).mono_set
            (Icc_subset_Icc_right hr.2))
      have hi2 : IntervalIntegrable
          (fun s ↦ F s ((hF_car p₀).forwardSol x₀ s) p₀) volume a r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (((hF_car p₀).integrableOn_comp ((hF_car p₀).continuousOn_forwardSol x₀)).mono_set
            (Icc_subset_Icc_right hr.2))
      have hcong : (∫ s in a..r, f₂ s ((hF_car (p₀ + hq.2)).forwardSol (x₀ + hq.1) s -
            (hF_car p₀).forwardSol x₀ s)) =
          ∫ s in a..r, (F s ((hF_car (p₀ + hq.2)).forwardSol (x₀ + hq.1) s) (p₀ + hq.2) -
            F s ((hF_car p₀).forwardSol x₀ s) p₀) :=
        intervalIntegral.integral_congr fun s _ ↦ by simp only [f₂, add_sub_cancel]
      change ((hF_car (p₀ + hq.2)).forwardSol (x₀ + hq.1) r - (hF_car p₀).forwardSol x₀ r) =
        ((hF_car (p₀ + hq.2)).forwardSol (x₀ + hq.1) a - (hF_car p₀).forwardSol x₀ a) +
          ∫ s in a..r, f₂ s ((hF_car (p₀ + hq.2)).forwardSol (x₀ + hq.1) s -
            (hF_car p₀).forwardSol x₀ s)
      rw [hcong, intervalIntegral.integral_sub hi1 hi2,
        (hF_car (p₀ + hq.2)).forwardSol_initial, (hF_car p₀).forwardSol_initial,
        (hF_car (p₀ + hq.2)).forwardSol_eq_add_intervalIntegral (x₀ + hq.1) r hr,
        (hF_car p₀).forwardSol_eq_add_intervalIntegral x₀ r hr]
      abel)
    t ht
  have hinit_eq : (hlin hq.2).forwardSol hq.1 a =
      ((hF_car (p₀ + hq.2)).forwardSol (x₀ + hq.1) - (hF_car p₀).forwardSol x₀) a := by
    simp only [Pi.sub_apply, (hlin hq.2).forwardSol_initial, (hF_car _).forwardSol_initial,
      add_sub_cancel_left]
  rw [hinit_eq, sub_self, norm_zero, zero_add] at hgr_err
  have hrem_int : (∫ s in a..t, ‖A s (z s) + B s hq.2 - f₂ s (z s)‖) ≤
      (ε / (C + 1)) * (M + 1) * ‖hq‖ * K := by
    have hAz_int := (hlin hq.2).integrableOn_comp
      (((hF_car (p₀ + hq.2)).continuousOn_forwardSol (x₀ + hq.1)).sub
        ((hF_car p₀).continuousOn_forwardSol x₀))
    calc _ ≤ ∫ s in a..t, (ε / (C + 1)) * k s * ((M + 1) * ‖hq‖) := by
          refine intervalIntegral.integral_mono_ae_restrict ht.1
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              ((hAz_int.mono_set (Icc_subset_Icc_right ht.2)).sub
                (hf₂_int.mono_set (Icc_subset_Icc_right ht.2))).norm)
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              (((hk_int.mono_set (Icc_subset_Icc_right ht.2)).const_mul _).mul_const _)) ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hδ_tay,
            ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hk_nn,
            ae_restrict_mem measurableSet_Icc] with s hts hks hsm
          have hsm_ab : s ∈ Icc a b := ⟨hsm.1, hsm.2.trans ht.2⟩
          rw [norm_sub_rev]
          calc ‖f₂ s (z s) - (A s (z s) + B s hq.2)‖
              ≤ (ε / (C + 1)) * k s * (‖z s‖ + ‖hq.2‖) := hts (z s) hq.2 (hdiff_δ s hsm_ab) hq_le
            _ ≤ (ε / (C + 1)) * k s * ((M + 1) * ‖hq‖) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                linarith [hdiff_M s hsm_ab, norm_snd_le hq]
      _ = (ε / (C + 1)) * ((M + 1) * ‖hq‖) * ∫ s in a..t, k s := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]; ring
      _ ≤ (ε / (C + 1)) * (M + 1) * ‖hq‖ * K := by
          calc _ ≤ (ε / (C + 1)) * ((M + 1) * ‖hq‖) * K :=
                mul_le_mul_of_nonneg_left (hK_mono t ht) (by positivity)
            _ = _ := by ring
  change ‖z t - ξ t‖ ≤ ε * ‖hq‖
  rw [norm_sub_rev]
  calc ‖ξ t - z t‖
      ≤ (∫ s in a..t, ‖A s (z s) + B s hq.2 - f₂ s (z s)‖) * Real.exp (∫ s in a..t, k s) := hgr_err
    _ ≤ ((ε / (C + 1)) * (M + 1) * ‖hq‖ * K) * Real.exp K :=
        mul_le_mul hrem_int (Real.exp_le_exp.mpr (hK_mono t ht)) (Real.exp_pos _).le (by positivity)
    _ = ε * (C / (C + 1)) * ‖hq‖ := by dsimp only [C]; ring
    _ ≤ ε * 1 * ‖hq‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((div_le_one hC_pos).mpr (by linarith)) hε.le)
        (norm_nonneg _)
    _ = ε * ‖hq‖ := by ring

end FrechetDifferentiability

section ViabilityOperators

/-- **Martin local viable control-to-state operator on arbitrary real Banach spaces (`13.05`).**
Let `K` be any closed subset (no convexity, boundedness, or finite dimension assumed) of an
arbitrary real Banach space `E`, and let `u : E → U` be a feedback control such that the
closed-loop field `x ↦ f x (u x)` is `L`-Lipschitz on `closedBall x₀ r` and satisfies Bouligand
tangency `f x (u x) ∈ posTangentConeAt K x` on `K ∩ closedBall x₀ r`. Then there exist `T > 0` and
a `C¹` viable trajectory `γ` on `[0, T]` solving `γ' = f(γ, u(γ))` and staying inside `K`.
Adapted from [martin1973] (differs from the autonomous Banach-space ODE theorem by expressing
tangency through an admissible state-dependent control selector). -/
@[main_result, cite martin1973
  "Local viable control-to-state operator on closed subsets of arbitrary Banach spaces"
  (relation := adapted)]
theorem local_viable_control_to_state_banach
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsClosed K)
    {f : E → U → E} {u : E → U} {U_ad : Set U}
    (hu_mem : ∀ x ∈ K, u x ∈ U_ad)
    {x₀ : E} (hx₀ : x₀ ∈ K)
    {L : NNReal} {r : ℝ} (hr : 0 < r)
    (hLip : LipschitzOnWith L (fun x ↦ f x (u x)) (closedBall x₀ r))
    (htan : ∀ x ∈ K ∩ closedBall x₀ r, f x (u x) ∈ posTangentConeAt K x) :
    ∃ T > 0, ∃ γ : ℝ → E,
      γ 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, γ t ∈ K) ∧
      (∀ t ∈ Icc 0 T, γ t = x₀ + ∫ s in (0 : ℝ)..t, f (γ s) (u (γ s))) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt γ (f (γ t) (u (γ t))) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, u (γ t) ∈ U_ad) := by
  obtain ⟨T, hT, γ, hγ0, hγK, hγint, hγder⟩ :=
    ODE.exists_local_viable_ode_of_lipschitz hK hx₀ hr hLip htan
  exact ⟨T, hT, γ, hγ0, hγK, hγint, hγder, fun t ht ↦ hu_mem (γ t) (hγK t ht)⟩

/-- **Forward invariance of arbitrary closed sets along maximal controlled trajectories (`13.05`).**
On an arbitrary real Hilbert space `H`, let `K ⊆ S.stateDomain` be closed (no convexity or finite
dimension required) and let `S : LocalControlledCaratheodorySystem H U` be driven by a measurable
a.e.-admissible control `u`. If `S.f t p (u t) ∈ posTangentConeAt K p` holds for all `p ∈ K` and
a.e. `t ≥ t₀` along every subinterval `[t₀, b]` with a uniform `L¹` Lipschitz modulus `k_b` on `K`,
then the entire maximal forward trajectory stays inside `K` on `[t₀, caraMaxTime)`.
Adapted from [clarke1998] (differs from the global fixed-horizon statement by establishing
invariance over the full maximal Carathéodory existence interval `[t₀, caraMaxTime)`). -/
@[main_result, cite clarke1998
  "Closed-set invariance along maximal controlled Caratheodory trajectories"
  (relation := adapted)]
theorem maximal_control_to_state_invariance_hilbert
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace U]
    (S : LocalControlledCaratheodorySystem H U) {K : Set H} (hK : IsClosed K)
    (t₀ : ℝ) {x₀ : H} (hx₀_dom : x₀ ∈ S.stateDomain) (hx₀_K : x₀ ∈ K)
    {u : ℝ → U} (hu_meas : Measurable u) (hu_adm : ∀ᵐ t, u t ∈ S.admissible t)
    (hlocal_lip : ∀ b : ℝ, t₀ < b → ∃ k_b : ℝ → ℝ,
      IntervalIntegrable k_b volume t₀ b ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ b), 0 ≤ k_b t) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ b), ∀ x : H, ∀ p ∈ K,
        ‖S.f t x (u t) - S.f t p (u t)‖ ≤ k_b t * ‖x - p‖))
    (htan : ∀ b : ℝ, t₀ < b → ∀ᵐ t ∂volume.restrict (Icc t₀ b),
      ∀ p ∈ K, S.f t p (u t) ∈ posTangentConeAt K p) :
    ∀ t : ℝ, t₀ ≤ t →
      (t : EReal) < ODE.caraMaxTime S.stateDomain (fun s x ↦ S.f s x (u s)) t₀ x₀ →
      ODE.caraMaxSol S.stateDomain (fun s x ↦ S.f s x (u s)) t₀ x₀ t ∈ K := by
  set fu : ℝ → H → H := fun s x ↦ S.f s x (u s)
  set γ : ℝ → H := ODE.caraMaxSol S.stateDomain fu t₀ x₀
  have hex := ODE.caratheodory_maximal_forward_extension
    (S.isLocalCaratheodoryOn hu_meas hu_adm) t₀ hx₀_dom
  intro t ht₀ htmax
  by_cases hEq : t = t₀
  · subst hEq; dsimp only [γ]; rw [hex.2.1]; exact hx₀_K
  · have hlt : t₀ < t := lt_of_le_of_ne ht₀ (Ne.symm hEq)
    have hsol := hex.2.2.1 t hlt htmax
    obtain ⟨k_b, hk_int, hk_nn, hk_lip⟩ := hlocal_lip t hlt
    refine ODE.mem_closed_of_ac_ae_tangent_lipschitz_hilbert hK hlt.le hsol.2.1 hk_int hk_nn
      (by rwa [hsol.2.2.1]) ?_ t ⟨hlt.le, le_rfl⟩
    filter_upwards [hsol.2.2.2.2, hk_lip, htan t hlt] with s hder hlip hts
    exact ⟨fu s (γ s), hder, fun p hp ↦ ⟨fu s p, hts p hp, hlip (γ s) p hp⟩⟩

end ViabilityOperators

end OptimizationDynamics.OptimalControl
