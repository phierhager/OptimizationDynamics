/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.OpenLoop
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Differentiability of Solution Operators, Needle Variations, and Adjoint Equations

This module formalizes roadmap items **13.14–13.15** for deterministic Bolza optimal control:

* **13.14** Differentiability of control-to-state operators (`hasFDerivAt_controlToState` on
  `C([a, b], V)` into `C([a, b], E)`, plus first-order needle variation asymptotics
  `needle_variation_tendsto` for general measurable control sets).
* **13.15** Adjoint equations (`existsUnique_adjoint_costate` and the adjoint gradient
  representation `adjoint_gradient_representation`).
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology Metric
open scoped InnerProductSpace

namespace OptimizationDynamics.OptimalControl

section HamiltonianAndCostate

variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Pontryagin Hamiltonian** for minimization of `Φ(x b) + ∫ L`:
`H(t, x, u, p) = ⟪p, f t x u⟫ - L t x u`.
Optimal controls maximize `H(t, x*(t), ·, p(t))` when the costate satisfies
`p'(t) = -∇_x H(t, x*(t), u*(t), p(t))` with terminal condition `p(b) = -∇ Φ(x*(b))`. -/
def pontryaginHamiltonian (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ)
    (t : ℝ) (x : H) (u : U) (p : H) : ℝ :=
  ⟪p, f t x u⟫_ℝ - L t x u

/-- **Adjoint costate predicate** for the Pontryagin backward linear ODE:
`p t = p_b + ∫ s in t..b, ((A s).adjoint (p s) - g s)` on `[a, b]`, i.e.,
`p'(t) = -(A t).adjoint (p t) + g t` almost everywhere with terminal value `p b = p_b`. -/
def IsAdjointCostate (A : ℝ → H →L[ℝ] H) (g : ℝ → H) (p_b : H) (a b : ℝ) (p : ℝ → H) : Prop :=
  ContinuousOn p (Icc a b) ∧
    ∀ t ∈ Icc a b, p t = p_b + ∫ s in t..b, ((A s).adjoint (p s) - g s)

/-- **13.15 Existence and uniqueness of the Pontryagin backward adjoint costate.**
Given `A ∈ L¹([a, b], H →L[ℝ] H)`, `g ∈ L¹([a, b], H)`, and terminal costate `p_b : H`, there
exists a unique continuous (indeed AC) costate `p` satisfying `IsAdjointCostate A g p_b a b p` on
`[a, b]`, together with its a.e. differential equation `p'(t) = -(A t).adjoint (p t) + g t`. -/
@[main_result, folklore]
theorem existsUnique_adjoint_costate
    {A : ℝ → H →L[ℝ] H} {g : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    (hg : IntegrableOn g (Icc a b)) (p_b : H) :
    ∃ p : ℝ → H, IsAdjointCostate A g p_b a b p ∧
      AbsolutelyContinuousOnInterval p a b ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt p (-((A t).adjoint (p t) - g t)) t) ∧
      ∀ q : ℝ → H, IsAdjointCostate A g p_b a b q → EqOn q p (Icc a b) := by
  obtain ⟨p, hp_ac, hpb, hp_eq, hp_der, hp_uniq⟩ :=
    ODE.existsUnique_backwardAdjointSol hab hA hAnorm hg.neg p_b
  refine ⟨p, ⟨?_, fun t ht ↦ ?_⟩, hp_ac, ?_, fun q hq ↦ ?_⟩
  · simpa only [uIcc_of_le hab] using hp_ac.continuousOn
  · simpa only [sub_eq_add_neg, Pi.neg_apply] using hp_eq t ht
  · filter_upwards [hp_der] with t ht
    simpa only [sub_eq_add_neg, neg_add, Pi.neg_apply] using ht
  · refine hp_uniq q hq.1 fun t ht ↦ ?_
    simpa only [sub_eq_add_neg, Pi.neg_apply] using hq.2 t ht

end HamiltonianAndCostate

section ControlToStateDifferentiability

/-- Tube-lemma uniform continuity along a compact curve in a general metric space. -/
private theorem uniform_continuous_along_compact_curve
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {a b : ℝ} (hab : a ≤ b) {γ : Icc a b → X} (hγ : Continuous γ)
    {F : X → Y} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : Icc a b, ∀ y : X, dist (γ t) y < δ → dist (F (γ t)) (F y) < ε := by
  have hcover : ∀ t : Icc a b, ∃ δ > 0,
      ∀ y : X, dist (γ t) y < 2 * δ → dist (F (γ t)) (F y) < ε / 2 := by
    intro t
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := γ t))
      (ε / 2) (half_pos hε)
    refine ⟨r / 2, half_pos hr_pos, fun y hy ↦ ?_⟩
    have hy' : dist y (γ t) < r := by
      rw [dist_comm]
      linarith
    rw [dist_comm]
    exact hr hy'
  choose rad hrad_pos hrad_spec using hcover
  let U : Icc a b → Set (Icc a b) := fun t ↦ {s : Icc a b | dist (γ s) (γ t) < rad t}
  have hU_open : ∀ t : Icc a b, IsOpen (U t) := fun t ↦
    isOpen_lt (hγ.dist continuous_const) continuous_const
  have hU_cover : (univ : Set (Icc a b)) ⊆ ⋃ t : Icc a b, U t := fun t _ ↦
    mem_iUnion.mpr ⟨t, by simp [U, hrad_pos t]⟩
  obtain ⟨S, hS_cover⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  have hS_ne : S.Nonempty := by
    obtain ⟨t₀, ht₀, _⟩ := mem_iUnion₂.mp (hS_cover (mem_univ ⟨a, left_mem_Icc.mpr hab⟩))
    exact ⟨t₀, ht₀⟩
  obtain ⟨t_min, _, hmin⟩ := S.exists_min_image rad hS_ne
  refine ⟨rad t_min, hrad_pos t_min, fun t y hy ↦ ?_⟩
  obtain ⟨c, hcS, htc⟩ := mem_iUnion₂.mp (hS_cover (mem_univ t))
  have hrad_le : rad t_min ≤ rad c := hmin c hcS
  have h1 : dist (F (γ c)) (F (γ t)) < ε / 2 :=
    hrad_spec c (γ t) (by rw [dist_comm]; exact htc.trans (lt_two_mul_self (hrad_pos c)))
  have h2 : dist (F (γ c)) (F y) < ε / 2 := by
    refine hrad_spec c y ?_
    calc dist (γ c) y ≤ dist (γ c) (γ t) + dist (γ t) y := dist_triangle _ _ _
      _ < rad c + rad t_min := add_lt_add (by rwa [dist_comm]) hy
      _ ≤ 2 * rad c := by linarith
  calc dist (F (γ t)) (F y)
    _ ≤ dist (F (γ t)) (F (γ c)) + dist (F (γ c)) (F y) := dist_triangle _ _ _
    _ = dist (F (γ c)) (F (γ t)) + dist (F (γ c)) (F y) := by rw [dist_comm (F (γ t))]
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- **13.14 Fréchet differentiability of the control-to-state operator.**
Let `E, V` be real Banach spaces (`[CompleteSpace E]`), `a ≤ b`, `x₀ : E`, and `f : ℝ → E → V → E`
be continuous with continuous joint Fréchet derivative `Df t x u : (E × V) →L[ℝ] E` having uniform
spatial/control operator bound `‖Df t (x, u)‖ ≤ M` for `t ∈ [a, b]`.
Let `stateOp u : C(Icc a b, E)` denote the trajectory solving `x'(t) = f t (x t) (u t)`,
`x a = x₀` on `[a, b]`. Then at every control `u₀ ∈ C(Icc a b, V)`, `stateOp` has Fréchet
derivative `L_lin : C(Icc a b, V) →L[ℝ] C(Icc a b, E)` given by the unique solution of the
linearized Carathéodory ODE
`L_lin h t = ∫ s in a..t, Df s (stateOp u₀ s, u₀ s) (L_lin h s, h s)`. -/
@[main_result, folklore]
theorem hasFDerivAt_controlToState
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → E → V → E) (Df : ℝ → (E × V) → (E × V) →L[ℝ] E)
    {a b : ℝ} (hab : a ≤ b) (x₀ : E) {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : Continuous (fun p : (ℝ × E) × V ↦ f p.1.1 p.1.2 p.2))
    (hDf_deriv : ∀ t ∈ Icc a b, ∀ z : E × V,
      HasFDerivAt (fun q : E × V ↦ f t q.1 q.2) (Df t z) z)
    (hDf_cont : Continuous (fun p : ℝ × (E × V) ↦ Df p.1 p.2))
    (hDf_bound : ∀ t ∈ Icc a b, ∀ z : E × V, ‖Df t z‖ ≤ M) :
    ∃ (stateOp : C(Icc a b, V) → C(Icc a b, E)),
      (∀ u : C(Icc a b, V), stateOp u ⟨a, left_mem_Icc.mpr hab⟩ = x₀ ∧
        ∀ t : Icc a b, (stateOp u t : E) =
          x₀ + ∫ s in a..(t : ℝ), f s (stateOp u (projIcc a b hab s)) (u (projIcc a b hab s))) ∧
      ∀ u₀ : C(Icc a b, V), ∃ L_lin : C(Icc a b, V) →L[ℝ] C(Icc a b, E),
        HasFDerivAt stateOp L_lin u₀ ∧
        ∀ h : C(Icc a b, V), ∀ t : Icc a b,
          (L_lin h t : E) = ∫ s in a..(t : ℝ),
            Df s (stateOp u₀ (projIcc a b hab s), u₀ (projIcc a b hab s))
              (L_lin h (projIcc a b hab s), h (projIcc a b hab s)) := by
  have hLip : ∀ t ∈ Icc a b, ∀ z₁ z₂ : E × V,
      ‖f t z₁.1 z₁.2 - f t z₂.1 z₂.2‖ ≤ M * ‖z₁ - z₂‖ :=
    fun t ht z₁ z₂ ↦ convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hDf_deriv t ht z).hasFDerivWithinAt)
      (fun z _ ↦ hDf_bound t ht z) (mem_univ z₂) (mem_univ z₁)
  have hcar : ∀ u : C(Icc a b, V), ODE.IsCaratheodoryLipschitzOn
      (fun t x ↦ f t x (u (projIcc a b hab t))) a b (fun _ ↦ M) := by
    intro u
    let u_ext : ℝ → V := fun t ↦ u (projIcc a b hab t)
    have hu_cont : Continuous u_ext := u.continuous.comp continuous_projIcc
    refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hM, fun x ↦ ?_, ?_, ?_⟩
    · have hc : Continuous fun t ↦ f t x (u_ext t) :=
        hf_cont.comp ((continuous_id.prodMk continuous_const).prodMk hu_cont)
      exact hc.continuousOn.aestronglyMeasurable measurableSet_Icc
    · have hc0 : Continuous fun t ↦ f t 0 (u_ext t) :=
        hf_cont.comp ((continuous_id.prodMk continuous_const).prodMk hu_cont)
      exact hc0.continuousOn.integrableOn_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x₁ x₂
      have h1 := hLip t ht (x₁, u_ext t) (x₂, u_ext t)
      have hnd : ‖(x₁, u_ext t) - (x₂, u_ext t)‖ = ‖x₁ - x₂‖ := by
        rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
          max_eq_left (norm_nonneg _)]
      rwa [hnd] at h1
  let stateOp : C(Icc a b, V) → C(Icc a b, E) := fun u ↦
    ⟨fun t ↦ (hcar u).forwardSol x₀ t,
      ((hcar u).continuousOn_forwardSol x₀).comp_continuous continuous_subtype_val
        (fun t ↦ t.2)⟩
  have hstate_eq : ∀ u : C(Icc a b, V), stateOp u ⟨a, left_mem_Icc.mpr hab⟩ = x₀ ∧
      ∀ t : Icc a b, (stateOp u t : E) = x₀ + ∫ s in a..(t : ℝ),
        f s (stateOp u (projIcc a b hab s)) (u (projIcc a b hab s)) := by
    intro u
    refine ⟨(hcar u).forwardSol_initial x₀, fun t ↦ ?_⟩
    have hsol := (hcar u).forwardSol_eq_add_intervalIntegral x₀ t.1 t.2
    change (hcar u).forwardSol x₀ t.1 =
      x₀ + ∫ s in a..t.1, f s (stateOp u (projIcc a b hab s)) (u (projIcc a b hab s))
    rw [hsol]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsI : s ∈ Icc a b := Icc_subset_Icc_right t.2.2 (uIcc_of_le t.2.1 ▸ hs)
    have hpr : (projIcc a b hab s : ℝ) = s := congrArg Subtype.val (projIcc_of_mem hab hsI)
    simp only [stateOp, ContinuousMap.coe_mk, hpr]
  let K_stab : ℝ := M * (b - a) * Real.exp (M * (b - a))
  have hK_nn : 0 ≤ K_stab := mul_nonneg (mul_nonneg hM (sub_nonneg.mpr hab)) (Real.exp_pos _).le
  have hstate_lip : ∀ u₁ u₂ : C(Icc a b, V), ∀ t : Icc a b,
      ‖stateOp u₁ t - stateOp u₂ t‖ ≤ K_stab * ‖u₁ - u₂‖ := by
    intro u₁ u₂ t
    let x₂ := (hcar u₂).forwardSol x₀
    let u₁_ext : ℝ → V := fun s ↦ u₁ (projIcc a b hab s)
    let u₂_ext : ℝ → V := fun s ↦ u₂ (projIcc a b hab s)
    have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral (hcar u₁)
      ((hcar u₁).continuousOn_forwardSol x₀) ((hcar u₂).continuousOn_forwardSol x₀)
      (f₂ := fun s y ↦ f s y (u₂ (projIcc a b hab s)))
      ((hcar u₂).integrableOn_comp ((hcar u₂).continuousOn_forwardSol x₀))
      (fun r hr ↦ by
        rw [(hcar u₁).forwardSol_initial]
        exact (hcar u₁).forwardSol_eq_add_intervalIntegral x₀ r hr)
      (fun r hr ↦ by
        rw [(hcar u₂).forwardSol_initial]
        exact (hcar u₂).forwardSol_eq_add_intervalIntegral x₀ r hr)
      t.1 t.2
    rw [(hcar u₁).forwardSol_initial, (hcar u₂).forwardSol_initial, sub_self, norm_zero, zero_add]
      at hbound
    have hpt_bd : ∀ s ∈ Icc a t.1, ‖f s (x₂ s) (u₁_ext s) - f s (x₂ s) (u₂_ext s)‖ ≤
        M * ‖u₁ - u₂‖ := by
      intro s hs
      have hsI : s ∈ Icc a b := Icc_subset_Icc_right t.2.2 hs
      have h1 := hLip s hsI (x₂ s, u₁_ext s) (x₂ s, u₂_ext s)
      have hnorm : ‖(x₂ s, u₁_ext s) - (x₂ s, u₂_ext s)‖ = ‖u₁_ext s - u₂_ext s‖ := by
        simp [Prod.norm_def]
      rw [hnorm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (ContinuousMap.norm_coe_le_norm (u₁ - u₂) (projIcc a b hab s)) hM)
    have hint_diff : (∫ s in a..t.1, ‖f s (x₂ s) (u₁_ext s) - f s (x₂ s) (u₂_ext s)‖) ≤
        M * (b - a) * ‖u₁ - u₂‖ := by
      have hi_ab : IntegrableOn
          (fun s ↦ ‖f s (x₂ s) (u₁_ext s) - f s (x₂ s) (u₂_ext s)‖) (Icc a b) :=
        (((hcar u₁).integrableOn_comp ((hcar u₂).continuousOn_forwardSol x₀)).sub
          ((hcar u₂).integrableOn_comp ((hcar u₂).continuousOn_forwardSol x₀))).norm
      have hi_diff : IntervalIntegrable
          (fun s ↦ ‖f s (x₂ s) (u₁_ext s) - f s (x₂ s) (u₂_ext s)‖) volume a t.1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
          (hi_ab.mono_set (Icc_subset_Icc_right t.2.2))
      have h1 := intervalIntegral.integral_mono_on t.2.1 hi_diff
        (intervalIntegrable_const (c := M * ‖u₁ - u₂‖)) hpt_bd
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      refine h1.trans ?_
      calc (t.1 - a) * (M * ‖u₁ - u₂‖)
        _ ≤ (b - a) * (M * ‖u₁ - u₂‖) :=
            mul_le_mul_of_nonneg_right (sub_le_sub_right t.2.2 a) (mul_nonneg hM (norm_nonneg _))
        _ = M * (b - a) * ‖u₁ - u₂‖ := by ring
    have hexp_le : Real.exp (∫ _ in a..t.1, M) ≤ Real.exp (M * (b - a)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a) hM)
    exact hbound.trans <|
      (mul_le_mul hint_diff hexp_le (Real.exp_pos _).le (by positivity)).trans_eq
        (by dsimp only [K_stab]; ring)
  refine ⟨stateOp, hstate_eq, fun u₀ ↦ ?_⟩
  let x₀_sol : ℝ → E := (hcar u₀).forwardSol x₀
  have hx₀_cont : Continuous fun s ↦ x₀_sol (projIcc a b hab s) :=
    ((hcar u₀).continuousOn_forwardSol x₀).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) (fun s ↦ (projIcc a b hab s).2)
  let u₀_ext : ℝ → V := fun s ↦ u₀ (projIcc a b hab s)
  have hu₀_cont : Continuous u₀_ext := u₀.continuous.comp continuous_projIcc
  let Df₀ : ℝ → (E × V) →L[ℝ] E := fun s ↦ Df s (x₀_sol (projIcc a b hab s), u₀_ext s)
  let A₀ : ℝ → E →L[ℝ] E := fun s ↦ (Df₀ s).comp (ContinuousLinearMap.inl ℝ E V)
  let B₀ : ℝ → V →L[ℝ] E := fun s ↦ (Df₀ s).comp (ContinuousLinearMap.inr ℝ E V)
  have hDf₀_cont : Continuous Df₀ :=
    hDf_cont.comp (continuous_id.prodMk (hx₀_cont.prodMk hu₀_cont))
  have hA₀_cont : Continuous A₀ :=
    ((ContinuousLinearMap.compL ℝ E (E × V) E).flip (ContinuousLinearMap.inl ℝ E V)).continuous.comp
      hDf₀_cont
  have hB₀_cont : Continuous B₀ :=
    ((ContinuousLinearMap.compL ℝ V (E × V) E).flip (ContinuousLinearMap.inr ℝ E V)).continuous.comp
      hDf₀_cont
  have hA₀_bd : ∀ s ∈ Icc a b, ‖A₀ s‖ ≤ M := fun s hs ↦
    ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦
      ((Df₀ s).le_opNorm (x, 0)).trans <| by
        have hx0 : ‖(x, (0 : V))‖ = ‖x‖ := by
          rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg x)]
        rw [hx0]
        exact mul_le_mul_of_nonneg_right (hDf_bound s hs _) (norm_nonneg x)
  have hB₀_bd : ∀ s ∈ Icc a b, ‖B₀ s‖ ≤ M := fun s hs ↦
    ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦
      ((Df₀ s).le_opNorm (0, v)).trans <| by
        have h0v : ‖((0 : E), v)‖ = ‖v‖ := by
          rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v)]
        rw [h0v]
        exact mul_le_mul_of_nonneg_right (hDf_bound s hs _) (norm_nonneg v)
  have hcar_lin : ∀ h : C(Icc a b, V), ODE.IsCaratheodoryLipschitzOn
      (fun s y ↦ A₀ s y + B₀ s (h (projIcc a b hab s))) a b (fun _ ↦ M) := by
    intro h
    let h_ext : ℝ → V := fun s ↦ h (projIcc a b hab s)
    have hh_cont : Continuous h_ext := h.continuous.comp continuous_projIcc
    have hB_cont : Continuous fun s ↦ B₀ s (h_ext s) := hB₀_cont.clm_apply hh_cont
    refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hM, fun y ↦ ?_, ?_, ?_⟩
    · exact ((hA₀_cont.clm_apply continuous_const).add hB_cont).continuousOn.aestronglyMeasurable
        measurableSet_Icc
    · exact ((hA₀_cont.clm_apply continuous_const).add hB_cont).continuousOn.integrableOn_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs y₁ y₂
      simpa only [add_sub_add_right_eq_sub, ← (A₀ s).map_sub] using
        ((A₀ s).le_opNorm (y₁ - y₂)).trans
          (mul_le_mul_of_nonneg_right (hA₀_bd s hs) (norm_nonneg _))
  let linMap : C(Icc a b, V) → C(Icc a b, E) := fun h ↦
    ⟨fun t ↦ (hcar_lin h).forwardSol 0 t,
      ((hcar_lin h).continuousOn_forwardSol 0).comp_continuous continuous_subtype_val
        (fun t ↦ t.2)⟩
  have hlin_add : ∀ h₁ h₂ : C(Icc a b, V), linMap (h₁ + h₂) = linMap h₁ + linMap h₂ := by
    intro h₁ h₂
    ext t
    let sumSol : ℝ → E := fun s ↦ (hcar_lin h₁).forwardSol 0 s + (hcar_lin h₂).forwardSol 0 s
    have hsum_cont : ContinuousOn sumSol (Icc a b) :=
      ((hcar_lin h₁).continuousOn_forwardSol 0).add ((hcar_lin h₂).continuousOn_forwardSol 0)
    have hsum_sol : ∀ s ∈ Icc a b, sumSol s = 0 + ∫ r in a..s,
        (A₀ r (sumSol r) + B₀ r ((h₁ + h₂) (projIcc a b hab r))) := by
      intro s hs
      have h1 := (hcar_lin h₁).forwardSol_eq_add_intervalIntegral 0 s hs
      have h2 := (hcar_lin h₂).forwardSol_eq_add_intervalIntegral 0 s hs
      have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (((hcar_lin h₁).integrableOn_comp ((hcar_lin h₁).continuousOn_forwardSol 0)).mono_set
          (Icc_subset_Icc_right hs.2))
      have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (((hcar_lin h₂).integrableOn_comp ((hcar_lin h₂).continuousOn_forwardSol 0)).mono_set
          (Icc_subset_Icc_right hs.2))
      dsimp only [sumSol]
      rw [h1, h2, zero_add, zero_add, zero_add, ← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      simp [map_add, ContinuousMap.add_apply]; abel
    exact ((hcar_lin (h₁ + h₂)).eqOn_forwardSol_of_eq_add_intervalIntegral hsum_cont hsum_sol
      t.2).symm
  have hlin_smul : ∀ (c : ℝ) (h : C(Icc a b, V)), linMap (c • h) = c • linMap h := by
    intro c h
    ext t
    let scSol : ℝ → E := fun s ↦ c • (hcar_lin h).forwardSol 0 s
    have hsc_cont : ContinuousOn scSol (Icc a b) :=
      ((hcar_lin h).continuousOn_forwardSol 0).const_smul c
    have hsc_sol : ∀ s ∈ Icc a b, scSol s = 0 + ∫ r in a..s,
        (A₀ r (scSol r) + B₀ r ((c • h) (projIcc a b hab r))) := by
      intro s hs
      have h1 := (hcar_lin h).forwardSol_eq_add_intervalIntegral 0 s hs
      dsimp only [scSol]
      rw [h1, zero_add, zero_add, ← intervalIntegral.integral_smul c]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      simp [map_smul, smul_add]
    exact ((hcar_lin (c • h)).eqOn_forwardSol_of_eq_add_intervalIntegral hsc_cont hsc_sol
      t.2).symm
  have hlin_bound : ∀ h : C(Icc a b, V), ‖linMap h‖ ≤ K_stab * ‖h‖ := by
    intro h
    rw [ContinuousMap.norm_le _ (mul_nonneg hK_nn (norm_nonneg h))]
    intro t
    have hbd := ODE.norm_sub_le_of_eq_add_intervalIntegral
      (hcar_lin h) ((hcar_lin h).continuousOn_forwardSol 0) (continuousOn_const (c := (0 : E)))
      (f₂ := fun _ _ ↦ (0 : E))
      (integrableOn_zero)
      (fun r hr ↦ by
        rw [(hcar_lin h).forwardSol_initial]
        exact (hcar_lin h).forwardSol_eq_add_intervalIntegral 0 r hr)
      (fun r _ ↦ by simp) t.1 t.2
    rw [(hcar_lin h).forwardSol_initial, sub_zero, sub_zero, norm_zero, zero_add] at hbd
    have hpt_bd : ∀ s ∈ Icc a t.1,
        ‖(A₀ s 0 + B₀ s (h (projIcc a b hab s))) - 0‖ ≤ M * ‖h‖ := by
      intro s hs
      have hsI : s ∈ Icc a b := Icc_subset_Icc_right t.2.2 hs
      rw [map_zero, zero_add, sub_zero]
      exact ((B₀ s).le_opNorm _).trans (mul_le_mul (hB₀_bd s hsI)
        (ContinuousMap.norm_coe_le_norm h (projIcc a b hab s))
        (norm_nonneg _) hM)
    have hint_diff : (∫ s in a..t.1,
        ‖(A₀ s 0 + B₀ s (h (projIcc a b hab s))) - 0‖) ≤
        M * (b - a) * ‖h‖ := by
      have hi_ab : IntegrableOn
          (fun s ↦ ‖(A₀ s 0 + B₀ s (h (projIcc a b hab s))) - 0‖) (Icc a b) := by
        have hi0 : IntegrableOn (fun s ↦ ‖A₀ s 0 + B₀ s (h (projIcc a b hab s))‖) (Icc a b) :=
          ((hcar_lin h).integrableOn_comp (continuousOn_const (c := (0 : E)))).norm
        simpa only [sub_zero] using hi0
      have hi_diff : IntervalIntegrable
          (fun s ↦ ‖(A₀ s 0 + B₀ s (h (projIcc a b hab s))) - 0‖) volume a t.1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
          (hi_ab.mono_set (Icc_subset_Icc_right t.2.2))
      have h1 := intervalIntegral.integral_mono_on t.2.1 hi_diff
        (intervalIntegrable_const (c := M * ‖h‖)) hpt_bd
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      refine h1.trans ?_
      calc (t.1 - a) * (M * ‖h‖) ≤ (b - a) * (M * ‖h‖) :=
            mul_le_mul_of_nonneg_right (sub_le_sub_right t.2.2 a) (mul_nonneg hM (norm_nonneg _))
        _ = M * (b - a) * ‖h‖ := by ring
    have hexp_le : Real.exp (∫ _ in a..t.1, M) ≤ Real.exp (M * (b - a)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a) hM)
    exact hbd.trans <|
      (mul_le_mul hint_diff hexp_le (Real.exp_pos _).le (by positivity)).trans_eq
        (by dsimp only [K_stab]; ring)
  let L_lin : C(Icc a b, V) →L[ℝ] C(Icc a b, E) :=
    LinearMap.mkContinuous ⟨⟨linMap, hlin_add⟩, hlin_smul⟩ K_stab hlin_bound
  refine ⟨L_lin, ?_, fun h t ↦ ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    let C_rad : ℝ := (max K_stab 1) * (b - a) * Real.exp (M * (b - a)) + 1
    have hC_pos : 0 < C_rad := by positivity
    let ε' : ℝ := ε / C_rad
    have hε' : 0 < ε' := div_pos hε hC_pos
    let γ : Icc a b → ℝ × (E × V) := fun t ↦ (t.1, (stateOp u₀ t, u₀ t))
    have hγ : Continuous γ :=
      continuous_subtype_val.prodMk ((stateOp u₀).continuous.prodMk u₀.continuous)
    obtain ⟨δ, hδ_pos, hδ_tube⟩ :=
      uniform_continuous_along_compact_curve hab hγ hDf_cont hε'
    let r : ℝ := δ / (max K_stab 1 + 1)
    have hr_pos : 0 < r := div_pos hδ_pos (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : C(Icc a b, V)) hr_pos] with h hh
    have hh_lt : ‖h‖ < r := by simpa only [mem_ball, dist_zero_right] using hh
    have hscale : max K_stab 1 * r < δ := by
      dsimp [r]
      calc max K_stab 1 * (δ / (max K_stab 1 + 1))
        _ < (max K_stab 1 + 1) * (δ / (max K_stab 1 + 1)) := by gcongr; linarith
        _ = δ := by field_simp
    rw [ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg h))]
    intro t
    let x_pert := (hcar (u₀ + h)).forwardSol x₀
    let dx := (hcar_lin h).forwardSol 0
    let w : ℝ → E := fun s ↦ x_pert s - x₀_sol s
    have hw_cont : ContinuousOn w (Icc a b) :=
      ((hcar (u₀ + h)).continuousOn_forwardSol x₀).sub ((hcar u₀).continuousOn_forwardSol x₀)
    have hrem_bd : ∀ s (hs : s ∈ Icc a b),
        ‖(f s (x_pert s) ((u₀ + h) ⟨s, hs⟩) - f s (x₀_sol s) (u₀ ⟨s, hs⟩)) -
          Df s (x₀_sol s, u₀ ⟨s, hs⟩) (w s, h ⟨s, hs⟩)‖ ≤
          ε' * (max K_stab 1 * ‖h‖) := by
      intro s hs
      let t_s : Icc a b := ⟨s, hs⟩
      let z₀ : E × V := (x₀_sol s, u₀ t_s)
      let z₁ : E × V := (x_pert s, (u₀ + h) t_s)
      have hz_diff : ‖z₁ - z₀‖ ≤ max K_stab 1 * ‖h‖ := by
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · have hx : ‖stateOp u₀ t_s - stateOp (u₀ + h) t_s‖ ≤ K_stab * ‖h‖ := by
            simpa only [sub_add_cancel_left, norm_neg] using hstate_lip u₀ (u₀ + h) t_s
          have hx' : ‖x₀_sol s - x_pert s‖ ≤ K_stab * ‖h‖ := hx
          rw [norm_sub_rev] at hx'
          exact hx'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        · have hu' : ‖(u₀ + h) t_s - u₀ t_s‖ ≤ ‖h‖ := by
            simpa only [ContinuousMap.add_apply, add_sub_cancel_left] using
              ContinuousMap.norm_coe_le_norm h t_s
          exact hu'.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))
      have hz_lt : ‖z₁ - z₀‖ < δ := hz_diff.trans_lt <|
        (mul_le_mul_of_nonneg_left hh_lt.le (by positivity)).trans_lt hscale
      let φ : (E × V) → E := fun q ↦ f s q.1 q.2 - Df s z₀ q
      have hφ_deriv : ∀ q ∈ closedBall z₀ ‖z₁ - z₀‖,
          HasFDerivWithinAt φ (Df s q - Df s z₀) (closedBall z₀ ‖z₁ - z₀‖) q := fun q _ ↦
        ((hDf_deriv s hs q).sub (Df s z₀).hasFDerivAt).hasFDerivWithinAt
      have hφ_norm : ∀ q ∈ closedBall z₀ ‖z₁ - z₀‖, ‖Df s q - Df s z₀‖ ≤ ε' := by
        intro q hq
        have hq_lt : dist z₀ q < δ := (mem_closedBall'.mp hq).trans_lt hz_lt
        have hγ_eq : γ t_s = (s, z₀) := rfl
        have hq_dist : dist (γ t_s) (s, q) < δ := by
          rw [hγ_eq, Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa using hδ_pos, hq_lt⟩
        have h_df := hδ_tube t_s (s, q) hq_dist
        rw [hγ_eq, dist_comm, dist_eq_norm] at h_df
        exact h_df.le
      have hmvt := convex_closedBall z₀ ‖z₁ - z₀‖ |>.norm_image_sub_le_of_norm_hasFDerivWithin_le
        hφ_deriv hφ_norm (mem_closedBall_self (norm_nonneg _))
        (mem_closedBall.mpr (by rw [dist_eq_norm]))
      have heq_φ : φ z₁ - φ z₀ =
          (f s (x_pert s) ((u₀ + h) t_s) - f s (x₀_sol s) (u₀ t_s)) -
            Df s z₀ (w s, h t_s) := by
        dsimp only [φ]
        have hsub : z₁ - z₀ = (w s, h t_s) := by
          ext <;> simp [z₁, z₀, w, ContinuousMap.add_apply]
        calc (f s z₁.1 z₁.2 - Df s z₀ z₁) - (f s z₀.1 z₀.2 - Df s z₀ z₀)
          _ = (f s z₁.1 z₁.2 - f s z₀.1 z₀.2) - (Df s z₀ z₁ - Df s z₀ z₀) := by abel
          _ = (f s z₁.1 z₁.2 - f s z₀.1 z₀.2) - Df s z₀ (z₁ - z₀) := by rw [← (Df s z₀).map_sub]
          _ = (f s (x_pert s) ((u₀ + h) t_s) - f s (x₀_sol s) (u₀ t_s)) -
                Df s z₀ (w s, h t_s) := by rw [hsub]
      rw [heq_φ] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left hz_diff hε'.le)
    have hgron : ∀ r ∈ Icc a b, ‖w r - dx r‖ ≤
        (ε' * (max K_stab 1 * ‖h‖) * (b - a)) + ∫ s in a..r, M * ‖w s - dx s‖ := by
      intro r hr
      have hw_eq : w r = ∫ s in a..r,
          (f s (x_pert s) ((u₀ + h) (projIcc a b hab s)) -
            f s (x₀_sol s) (u₀ (projIcc a b hab s))) := by
        have h1 := (hcar (u₀ + h)).forwardSol_eq_add_intervalIntegral x₀ r hr
        have h2 := (hcar u₀).forwardSol_eq_add_intervalIntegral x₀ r hr
        have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (((hcar (u₀ + h)).integrableOn_comp ((hcar (u₀ + h)).continuousOn_forwardSol x₀)).mono_set
            (Icc_subset_Icc_right hr.2))
        have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (((hcar u₀).integrableOn_comp ((hcar u₀).continuousOn_forwardSol x₀)).mono_set
            (Icc_subset_Icc_right hr.2))
        dsimp only [w, x_pert, x₀_sol]
        rw [h1, h2, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
      have hdx_eq : dx r = ∫ s in a..r,
          (A₀ s (dx s) + B₀ s (h (projIcc a b hab s))) := by
        simpa only [zero_add] using (hcar_lin h).forwardSol_eq_add_intervalIntegral 0 r hr
      have hi_w : IntervalIntegrable (fun s ↦
          f s (x_pert s) ((u₀ + h) (projIcc a b hab s)) -
            f s (x₀_sol s) (u₀ (projIcc a b hab s))) volume a r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((((hcar (u₀ + h)).integrableOn_comp ((hcar (u₀ + h)).continuousOn_forwardSol x₀)).sub
            ((hcar u₀).integrableOn_comp ((hcar u₀).continuousOn_forwardSol x₀))).mono_set
              (Icc_subset_Icc_right hr.2))
      have hi_dx : IntervalIntegrable (fun s ↦
          A₀ s (dx s) + B₀ s (h (projIcc a b hab s))) volume a r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (((hcar_lin h).integrableOn_comp ((hcar_lin h).continuousOn_forwardSol 0)).mono_set
            (Icc_subset_Icc_right hr.2))
      have hi_bd : IntervalIntegrable (fun s ↦
          M * ‖w s - dx s‖ + ε' * (max K_stab 1 * ‖h‖)) volume a r := by
        have hcont_wdx : ContinuousOn (fun s ↦ w s - dx s) (Icc a b) :=
          hw_cont.sub ((hcar_lin h).continuousOn_forwardSol 0)
        have hi_ab : IntegrableOn (fun s ↦ M * ‖w s - dx s‖ + ε' * (max K_stab 1 * ‖h‖))
            (Icc a b) :=
          (hcont_wdx.norm.integrableOn_Icc.const_mul M).add
            (integrableOn_const (hs := measure_Icc_lt_top.ne))
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hi_ab.mono_set (Icc_subset_Icc_right hr.2))
      have hpt_sub : ∀ s ∈ Ioc a r,
          ‖(f s (x_pert s) ((u₀ + h) (projIcc a b hab s)) -
              f s (x₀_sol s) (u₀ (projIcc a b hab s))) -
            (A₀ s (dx s) + B₀ s (h (projIcc a b hab s)))‖ ≤
            M * ‖w s - dx s‖ + ε' * (max K_stab 1 * ‖h‖) := by
        intro s hs
        have hsI : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans hr.2⟩
        have hpr : projIcc a b hab s = ⟨s, hsI⟩ := projIcc_of_mem hab hsI
        have heq_D : A₀ s (w s) + B₀ s (h ⟨s, hsI⟩) =
            Df s (x₀_sol s, u₀ ⟨s, hsI⟩) (w s, h ⟨s, hsI⟩) := by
          dsimp only [A₀, B₀, Df₀, u₀_ext]
          simp only [hpr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
            ContinuousLinearMap.inr_apply]
          rw [← (Df s (x₀_sol s, u₀ ⟨s, hsI⟩)).map_add]
          congr 1; ext <;> simp
        have heq_split :
            (f s (x_pert s) ((u₀ + h) (projIcc a b hab s)) -
                f s (x₀_sol s) (u₀ (projIcc a b hab s))) -
              (A₀ s (dx s) + B₀ s (h (projIcc a b hab s))) =
              A₀ s (w s - dx s) +
                ((f s (x_pert s) ((u₀ + h) ⟨s, hsI⟩) - f s (x₀_sol s) (u₀ ⟨s, hsI⟩)) -
                  Df s (x₀_sol s, u₀ ⟨s, hsI⟩) (w s, h ⟨s, hsI⟩)) := by
          simp_rw [hpr, ← heq_D, (A₀ s).map_sub]
          abel
        rw [heq_split]
        refine (norm_add_le _ _).trans (add_le_add ?_ (hrem_bd s hsI))
        exact ((A₀ s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA₀_bd s hsI) (norm_nonneg _))
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le hr.1
        (Eventually.of_forall hpt_sub) hi_bd
      rw [hw_eq, hdx_eq, ← intervalIntegral.integral_sub hi_w hi_dx]
      refine hnorm_le.trans ?_
      have hm_ab : IntegrableOn (fun s ↦ M * ‖w s - dx s‖) (Icc a b) :=
        (hw_cont.sub ((hcar_lin h).continuousOn_forwardSol 0)).norm.integrableOn_Icc.const_mul M
      have hm_i : IntervalIntegrable (fun s ↦ M * ‖w s - dx s‖) volume a r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hm_ab.mono_set (Icc_subset_Icc_right hr.2))
      have hc_i : IntervalIntegrable (fun _ : ℝ ↦ ε' * (max K_stab 1 * ‖h‖)) volume a r :=
        intervalIntegrable_const
      rw [intervalIntegral.integral_add hm_i hc_i, intervalIntegral.integral_const, smul_eq_mul]
      calc (∫ s in a..r, M * ‖w s - dx s‖) + (r - a) * (ε' * (max K_stab 1 * ‖h‖))
        _ ≤ (∫ s in a..r, M * ‖w s - dx s‖) + (b - a) * (ε' * (max K_stab 1 * ‖h‖)) := by
            have hnn_c : 0 ≤ ε' * (max K_stab 1 * ‖h‖) :=
              mul_nonneg hε'.le (mul_nonneg (zero_le_one.trans (le_max_right _ _)) (norm_nonneg _))
            gcongr; exact hr.2
        _ = ε' * (max K_stab 1 * ‖h‖) * (b - a) + ∫ s in a..r, M * ‖w s - dx s‖ := by ring
    have hgron_res := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (hw_cont.sub ((hcar_lin h).continuousOn_forwardSol 0)).norm
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hM) hgron t.1 t.2
    have hexp_eq : Real.exp (∫ _ in a..t.1, M) ≤ Real.exp (M * (b - a)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a) hM)
    have hfin : ‖w t.1 - dx t.1‖ ≤
        ε' * (max K_stab 1 * (b - a) * Real.exp (M * (b - a))) * ‖h‖ := by
      calc ‖w t.1 - dx t.1‖
        _ ≤ (ε' * (max K_stab 1 * ‖h‖) * (b - a)) * Real.exp (∫ _ in a..t.1, M) := hgron_res
        _ ≤ (ε' * (max K_stab 1 * ‖h‖) * (b - a)) * Real.exp (M * (b - a)) := by
            have hnn_l : 0 ≤ ε' * (max K_stab 1 * ‖h‖) * (b - a) :=
              mul_nonneg (mul_nonneg hε'.le
                (mul_nonneg (zero_le_one.trans (le_max_right _ _)) (norm_nonneg _)))
                (sub_nonneg.mpr hab)
            gcongr
        _ = ε' * (max K_stab 1 * (b - a) * Real.exp (M * (b - a))) * ‖h‖ := by ring
    have hC_le : ε' * (max K_stab 1 * (b - a) * Real.exp (M * (b - a))) ≤ ε := by
      dsimp only [ε']
      rw [div_mul_eq_mul_div, div_le_iff₀ hC_pos]
      have h1 : max K_stab 1 * (b - a) * Real.exp (M * (b - a)) ≤ C_rad := by
        dsimp [C_rad]; linarith
      exact mul_le_mul_of_nonneg_left h1 hε.le
    exact hfin.trans (mul_le_mul_of_nonneg_right hC_le (norm_nonneg h))
  · have hsol := (hcar_lin h).forwardSol_eq_add_intervalIntegral 0 t.1 t.2
    rw [zero_add] at hsol
    change (hcar_lin h).forwardSol 0 t.1 = _
    rw [hsol]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsI : s ∈ Icc a b := Icc_subset_Icc_right t.2.2 (uIcc_of_le t.2.1 ▸ hs)
    have hpr : projIcc a b hab s = ⟨s, hsI⟩ := projIcc_of_mem hab hsI
    dsimp only [A₀, B₀, Df₀, u₀_ext]
    rw [hpr]
    change (Df s (x₀_sol s, u₀ ⟨s, hsI⟩) ∘SL ContinuousLinearMap.inl ℝ E V)
        ((hcar_lin h).forwardSol 0 s) +
      (Df s (x₀_sol s, u₀ ⟨s, hsI⟩) ∘SL ContinuousLinearMap.inr ℝ E V) (h ⟨s, hsI⟩) =
      (Df s (x₀_sol s, u₀ ⟨s, hsI⟩)) ((hcar_lin h).forwardSol 0 s, h ⟨s, hsI⟩)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply]
    rw [← (Df s (x₀_sol s, u₀ ⟨s, hsI⟩)).map_add]
    congr 1; ext <;> simp

/-- **13.15 Adjoint gradient representation for Bolza optimal control.**
For a `C¹` Bolza problem on a real Hilbert space `H` with linearized state equation
`δx t = ∫ s in a..t, (A s (δx s) + B s (h s))`, if `p` satisfies `IsAdjointCostate A gradL
(-gradΦ)`, then the first-order Bolza cost variation equals the control inner product against the
Hamiltonian gradient `-⟪p t, B t (h t)⟫ + D_u L(t)(h t)`. -/
@[main_result, folklore]
theorem adjoint_gradient_representation
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℝ → H →L[ℝ] H} {B : ℝ → V →L[ℝ] H} {gradL : ℝ → H} {gradLu : ℝ → V →L[ℝ] ℝ}
    {a b : ℝ} (hab : a ≤ b) (gradΦ : H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    (hgradL : IntegrableOn gradL (Icc a b))
    {p : ℝ → H} (hp : IsAdjointCostate A gradL (-gradΦ) a b p)
    (h : ℝ → V) (hBh : IntegrableOn (fun t ↦ B t (h t)) (Icc a b))
    (hgradLu : IntegrableOn (fun t ↦ gradLu t (h t)) (Icc a b))
    (δx : ℝ → H) (hδx_cont : ContinuousOn δx (Icc a b))
    (hδx_sol : ∀ t ∈ Icc a b, δx t = ∫ s in a..t, (A s (δx s) + B s (h s))) :
    ⟪gradΦ, δx b⟫_ℝ + ∫ t in a..b, (⟪gradL t, δx t⟫_ℝ + gradLu t (h t)) =
      ∫ t in a..b, (gradLu t (h t) - ⟪p t, B t (h t)⟫_ℝ) := by
  have hpb : p b = -gradΦ := by
    rw [hp.2 b (right_mem_Icc.mpr hab), intervalIntegral.integral_same, add_zero]
  have hdual := ODE.inner_adjoint_sub_eq_integral hab hA hAnorm hBh hgradL.neg hδx_cont hp.1
    (fun t ht ↦ by
      rw [hδx_sol a (left_mem_Icc.mpr hab), intervalIntegral.integral_same, zero_add]
      exact hδx_sol t ht)
    (fun t ht ↦ by
      rw [hpb]; simpa only [sub_eq_add_neg, Pi.neg_apply] using hp.2 t ht)
  have hδxa : δx a = 0 := by
    rw [hδx_sol a (left_mem_Icc.mpr hab), intervalIntegral.integral_same]
  rw [hδxa, hpb, inner_zero_right, sub_zero, inner_neg_left] at hdual
  have h1 : IntervalIntegrable (fun t ↦ ⟪gradL t, δx t⟫_ℝ) volume a b := by
    obtain ⟨Kδ, hKδ⟩ := isCompact_Icc.exists_bound_of_continuousOn hδx_cont
    have hgi : IntegrableOn (fun t ↦ ‖gradL t‖ * ‖δx t‖) (Icc a b) := by
      refine (hgradL.norm.mul_const Kδ).mono'
        (hgradL.norm.aestronglyMeasurable.mul
          (hδx_cont.norm.aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hKδ t ht) (norm_nonneg _)
    have h_meas :
        AEStronglyMeasurable (fun t ↦ ⟪gradL t, δx t⟫_ℝ) (volume.restrict (Icc a b)) :=
      continuous_inner.comp_aestronglyMeasurable
        (hgradL.aestronglyMeasurable.prodMk (hδx_cont.aestronglyMeasurable measurableSet_Icc))
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hgi.mono' h_meas (Eventually.of_forall fun t ↦ norm_inner_le_norm (gradL t) (δx t)))
  have h2 : IntervalIntegrable (fun t ↦ ⟪p t, B t (h t)⟫_ℝ) volume a b := by
    have hpi : IntegrableOn (fun t ↦ ‖p t‖ * ‖B t (h t)‖) (Icc a b) := by
      obtain ⟨Kp, hKp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp.1
      refine (hBh.norm.const_mul Kp).mono'
        ((hp.1.norm.aestronglyMeasurable measurableSet_Icc).mul hBh.norm.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hKp t ht) (norm_nonneg _)
    have h_meas :
        AEStronglyMeasurable (fun t ↦ ⟪p t, B t (h t)⟫_ℝ) (volume.restrict (Icc a b)) :=
      continuous_inner.comp_aestronglyMeasurable
        ((hp.1.aestronglyMeasurable measurableSet_Icc).prodMk hBh.aestronglyMeasurable)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hpi.mono' h_meas (Eventually.of_forall fun t ↦ norm_inner_le_norm (p t) (B t (h t))))
  have h3 : IntervalIntegrable (fun t ↦ gradLu t (h t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hgradLu
  have h_eq : (∫ t in a..b, (⟪p t, B t (h t)⟫_ℝ - ⟪(-gradL) t, δx t⟫_ℝ)) =
      (∫ t in a..b, ⟪p t, B t (h t)⟫_ℝ) + ∫ t in a..b, ⟪gradL t, δx t⟫_ℝ := by
    have hneg_simp : (fun t ↦ ⟪p t, B t (h t)⟫_ℝ - ⟪(-gradL) t, δx t⟫_ℝ) =
        fun t ↦ ⟪p t, B t (h t)⟫_ℝ + ⟪gradL t, δx t⟫_ℝ := by
      ext t; simp [Pi.neg_apply, inner_neg_left]
    rw [hneg_simp, intervalIntegral.integral_add h2 h1]
  rw [h_eq] at hdual
  rw [intervalIntegral.integral_add h1 h3, intervalIntegral.integral_sub h3 h2]
  linarith

end ControlToStateDifferentiability

section NeedleVariation

/-- Helper converting interval-integral differentiability at `t₀` into left Lebesgue-point
convergence `ε⁻¹ • ∫ (t₀ - ε)..t₀, g s → L`. -/
theorem tendsto_inv_smul_intervalIntegral_of_hasDerivAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {c t₀ r : ℝ} {L : F} (hr : 0 < r) (hcr : c ≤ t₀ - r)
    (hc : IntervalIntegrable g volume c t₀)
    (hd : HasDerivAt (fun t ↦ ∫ s in c..t, g s) L t₀) :
    Tendsto (fun ε ↦ ε⁻¹ • ∫ s in (t₀ - ε)..t₀, g s) (𝓝[>] 0) (𝓝 L) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  have hcomp : Tendsto (fun ε : ℝ ↦ t₀ - ε) (𝓝[>] 0) (𝓝[≠] t₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : ContinuousAt (fun ε : ℝ ↦ t₀ - ε) 0 :=
        (continuous_const.sub continuous_id).continuousAt
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact fun heq ↦ hε.ne' (sub_eq_self.mp heq)
  have hlim := hslope.comp hcomp
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with ε ⟨hε_pos, hε_lt⟩
  have hmem : t₀ - ε ∈ Icc c t₀ := ⟨by linarith, by linarith⟩
  have h1 := hc.mono_set
    (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le (by linarith : c ≤ t₀) ▸ hmem))
  have h2 := hc.mono_set
    (uIcc_subset_uIcc (uIcc_of_le (by linarith : c ≤ t₀) ▸ hmem) right_mem_uIcc)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
  dsimp only [Function.comp_def, slope_def_module]
  have hdiff : (∫ s in c..(t₀ - ε), g s) - ∫ s in c..t₀, g s = -∫ s in (t₀ - ε)..t₀, g s := by
    rw [← hsplit]; abel
  rw [hdiff, sub_sub_cancel_left, inv_neg, neg_smul, smul_neg, neg_neg]

/-- Continuity of `ε ↦ ∫ s in (t₀ - ε)..t₀, g s → 0` as `ε → 0⁺` for any `g ∈ L¹([c, t₀])`. -/
theorem tendsto_intervalIntegral_sub_left_zero
    {g : ℝ → ℝ} {c t₀ r : ℝ} (hr : 0 < r) (hcr : c ≤ t₀ - r)
    (hg : IntegrableOn g (Icc c t₀)) :
    Tendsto (fun ε ↦ ∫ s in (t₀ - ε)..t₀, g s) (𝓝[>] 0) (𝓝 0) := by
  have hct₀ : c ≤ t₀ := by linarith
  have hprim := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hct₀ ▸ hg)
  rw [uIcc_of_le hct₀] at hprim
  have ht₀_mem : t₀ ∈ Icc c t₀ := ⟨hct₀, le_rfl⟩
  have hcont_at : ContinuousWithinAt (fun t ↦ ∫ s in c..t, g s) (Icc c t₀) t₀ := hprim t₀ ht₀_mem
  have hcomp : Tendsto (fun ε : ℝ ↦ t₀ - ε) (𝓝[>] 0) (𝓝[Icc c t₀] t₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : ContinuousAt (fun ε : ℝ ↦ t₀ - ε) 0 :=
        (continuous_const.sub continuous_id).continuousAt
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hr] with ε ⟨hε_pos, hε_lt⟩
      exact ⟨by linarith, by linarith⟩
  have hlim := (hcont_at.tendsto.comp hcomp).const_sub (∫ s in c..t₀, g s)
  rw [sub_self] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with ε ⟨hε_pos, hε_lt⟩
  have hsub := intervalIntegral.integral_interval_sub_left
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hct₀).mpr hg)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : c ≤ t₀ - ε)).mpr
      (hg.mono_set (Icc_subset_Icc_right (by linarith))))
  change (∫ s in c..t₀, g s) - ∫ s in c..(t₀ - ε), g s = ∫ s in (t₀ - ε)..t₀, g s
  rw [hsub]

/-- Admissibility helper for needle perturbations restricted to `[t₀ - r, t₀]`. -/
theorem needle_admissible_of_lt
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace U]
    (S : ControlledCaratheodorySystem E U) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    {t₀ r ε : ℝ} (_har : S.a ≤ t₀ - r) (_ht₀b : t₀ ≤ S.b) (_hε_lt : ε < r)
    {v : U} (hv_ad : ∀ t ∈ Ioc (t₀ - r) t₀, v ∈ S.admissible t) :
    IsOpenLoopAdmissible S.admissible S.a S.b (needleControl u t₀ ε v) :=
  (openLoop_needle_admissible hu t₀ ε fun t ht ↦
    hv_ad t ⟨by linarith [ht.2.1], ht.2.2⟩).1

/-- Trajectory increment formula `S.state x₀ hu t₂ - S.state x₀ hu t₁ = ∫ s in t₁..t₂, ...`
for any `t₁, t₂ ∈ [S.a, S.b]` with `t₁ ≤ t₂`. -/
private theorem state_sub_eq_intervalIntegral
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace U]
    (S : ControlledCaratheodorySystem E U) (x₀ : E) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    {t₁ t₂ : ℝ} (ht₁ : S.a ≤ t₁) (h12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ S.b) :
    S.state x₀ hu t₂ - S.state x₀ hu t₁ =
      ∫ s in t₁..t₂, S.f s (S.state x₀ hu s) (u s) := by
  have hint : IntegrableOn (fun s ↦ S.f s (S.state x₀ hu s) (u s)) (Icc S.a S.b) :=
    (S.isCaratheodoryLipschitzOn hu).integrableOn_comp (S.continuousOn_state x₀ hu)
  have hi1 : IntervalIntegrable (fun s ↦ S.f s (S.state x₀ hu s) (u s)) volume S.a t₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁).mpr
      (hint.mono_set (Icc_subset_Icc_right (h12.trans ht₂)))
  have hi2 : IntervalIntegrable (fun s ↦ S.f s (S.state x₀ hu s) (u s)) volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h12).mpr
      (hint.mono_set (Icc_subset_Icc ht₁ ht₂))
  have hs := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have h1 := S.state_eq_add_intervalIntegral x₀ hu ⟨ht₁, h12.trans ht₂⟩
  have h2 := S.state_eq_add_intervalIntegral x₀ hu ⟨ht₁.trans h12, ht₂⟩
  rw [h2, h1, ← hs]; abel

/-- Needle variation estimates yielding both the `O(ε)` state perturbation bound on
`[t₀ - ε, S.b]` and uniform convergence `ε⁻¹ • (x_ε - x) → δx` on `[t₀, S.b]`. -/
theorem needle_variation_estimates
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace U]
    (S : ControlledCaratheodorySystem E U) (x₀ : E) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    {t₀ r : ℝ} (ht₀ : t₀ ∈ Ioc S.a S.b) (hr : 0 < r) (har : S.a ≤ t₀ - r)
    {v : U} (hv_ad : ∀ t ∈ Ioc (t₀ - r) t₀, v ∈ S.admissible t)
    {A : ℝ → E →L[ℝ] E} (hA : AEStronglyMeasurable A (volume.restrict (Icc S.a S.b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc S.a S.b))
    (hf_taylor : ∀ η > 0, ∃ δ > 0, ∀ᵐ s ∂volume.restrict (Icc t₀ S.b), ∀ y,
      ‖y - S.state x₀ hu s‖ ≤ δ →
        ‖S.f s y (u s) - S.f s (S.state x₀ hu s) (u s) - A s (y - S.state x₀ hu s)‖ ≤
          η * ‖y - S.state x₀ hu s‖)
    {δx₀ : E}
    (hjump : Tendsto (fun ε ↦ ε⁻¹ • ∫ s in (t₀ - ε)..t₀,
      (S.f s (S.state x₀ hu s) v - S.f s (S.state x₀ hu s) (u s))) (𝓝[>] 0) (𝓝 δx₀))
    (hjump_norm : ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] 0,
      ∫ s in (t₀ - ε)..t₀, ‖S.f s (S.state x₀ hu s) v - S.f s (S.state x₀ hu s) (u s)‖ ≤ C * ε)
    {δx : ℝ → E} (hδx_cont : ContinuousOn δx (Icc t₀ S.b))
    (hδx_sol : ∀ t ∈ Icc t₀ S.b, δx t = δx₀ + ∫ s in t₀..t, A s (δx s)) :
    let x_pert := fun ε t ↦ if hε : 0 < ε ∧ ε < r then
      S.state x₀ (needle_admissible_of_lt S hu har ht₀.2 hε.2 hv_ad) t else S.state x₀ hu t
    (∃ M_all > 0, ∀ᶠ ε in 𝓝[>] 0, 0 < ε ∧ ε < r ∧
      ∀ t ∈ Icc (t₀ - ε) S.b, ‖x_pert ε t - S.state x₀ hu t‖ ≤ M_all * ε) ∧
    TendstoUniformlyOn (fun ε t ↦ ε⁻¹ • (x_pert ε t - S.state x₀ hu t)) δx (𝓝[>] 0)
      (Icc t₀ S.b) := by
  classical
  let x : ℝ → E := S.state x₀ hu
  have hx_cont : ContinuousOn x (Icc S.a S.b) := S.continuousOn_state x₀ hu
  let hne_r : IsOpenLoopAdmissible S.admissible S.a S.b (needleControl u t₀ r v) :=
    (openLoop_needle_admissible hu t₀ r fun t ht ↦ hv_ad t ht.2).1
  have hfv_int_r : IntegrableOn (fun s ↦ S.f s (x s) v) (Icc (t₀ - r) t₀) := by
    have hr_int := ((S.isCaratheodoryLipschitzOn hne_r).integrableOn_comp hx_cont).mono_set
      (Icc_subset_Icc har ht₀.2)
    have hr_ioc : IntegrableOn (fun s ↦ S.f s (x s) v) (Ioc (t₀ - r) t₀) := by
      refine (hr_int.mono_set Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
      intro s hs; simp [needleControl, hs]
    exact hr_ioc.congr_set_ae Ioc_ae_eq_Icc.symm
  have hfu_int_r : IntegrableOn (fun s ↦ S.f s (x s) (u s)) (Icc (t₀ - r) t₀) :=
    ((S.isCaratheodoryLipschitzOn hu).integrableOn_comp hx_cont).mono_set
      (Icc_subset_Icc har ht₀.2)
  have hdiff_int_r :
      IntegrableOn (fun s ↦ S.f s (x s) v - S.f s (x s) (u s)) (Icc (t₀ - r) t₀) :=
    hfv_int_r.sub hfu_int_r
  have hv_lip_r : ∀ᵐ s ∂volume.restrict (Icc (t₀ - r) t₀), ∀ y₁ y₂ : E,
      ‖S.f s y₁ v - S.f s y₂ v‖ ≤ S.k s * ‖y₁ - y₂‖ := by
    have h1 := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc har ht₀.2) S.hf_lip
    have h_ioc : ∀ᵐ s ∂volume.restrict (Ioc (t₀ - r) t₀), ∀ y₁ y₂ : E,
        ‖S.f s y₁ v - S.f s y₂ v‖ ≤ S.k s * ‖y₁ - y₂‖ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self : Ioc (t₀ - r) t₀ ⊆ Icc (t₀ - r) t₀) h1,
        ae_restrict_mem (by exact measurableSet_Ioc : MeasurableSet (Ioc (t₀ - r) t₀))]
        with s hs_lip hs_mem y₁ y₂
      exact hs_lip v (hv_ad s hs_mem) y₁ y₂
    exact (Measure.restrict_congr_set
      (Ioc_ae_eq_Icc (a := t₀ - r) (b := t₀) (μ := volume))).symm ▸ h_ioc
  obtain ⟨C, hC_ev⟩ := hjump_norm
  let E_k : ℝ := Real.exp (∫ s in S.a..S.b, S.k s)
  have hE_k_ge : 1 ≤ E_k := by
    rw [Real.one_le_exp_iff, intervalIntegral.integral_of_le S.hab]
    exact setIntegral_nonneg_ae measurableSet_Ioc
      ((ae_restrict_iff' measurableSet_Ioc).mp
        (ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self : Ioc S.a S.b ⊆ Icc S.a S.b) S.hk_nn))
  let M₁ : ℝ := max C 1 * E_k
  have hM₁_pos : 0 < M₁ := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (Real.exp_pos _)
  let M_all : ℝ := max M₁ (M₁ * E_k)
  have hM_all_pos : 0 < M_all := lt_of_lt_of_le hM₁_pos (le_max_left _ _)
  let x_pert := fun ε t ↦ if hε : 0 < ε ∧ ε < r then
    S.state x₀ (needle_admissible_of_lt S hu har ht₀.2 hε.2 hv_ad) t else x t
  have hbound_pre : ∀ᶠ ε in 𝓝[>] 0, 0 < ε ∧ ε < r ∧
      (∀ t ∈ Icc (t₀ - ε) t₀, ‖x_pert ε t - x t‖ ≤ M₁ * ε) ∧
      (∀ t ∈ Icc (t₀ - ε) S.b, ‖x_pert ε t - x t‖ ≤ M_all * ε) := by
    filter_upwards [Ioo_mem_nhdsGT hr, hC_ev] with ε ⟨hε_pos, hε_lt⟩ hC_ε
    have hε : 0 < ε ∧ ε < r := ⟨hε_pos, hε_lt⟩
    let hne_ε := needle_admissible_of_lt S hu har ht₀.2 hε_lt hv_ad
    let x_ε := S.state x₀ hne_ε
    have hx_pert_eq : x_pert ε = x_ε := by ext t; simp [x_pert, hε, x_ε]
    rw [hx_pert_eq]
    have h_bef : x_ε (t₀ - ε) = x (t₀ - ε) :=
      S.controlToState_needle_eqOn_before x₀ hu t₀ ε
        (fun t ht ↦ hv_ad t ⟨by linarith [ht.2.1], ht.2.2⟩) hne_ε
        ⟨by linarith, le_min (by linarith [ht₀.2]) le_rfl⟩
    have hk_sub : IntegrableOn S.k (Icc (t₀ - ε) t₀) :=
      S.hk_int.mono_set (Icc_subset_Icc (by linarith) ht₀.2)
    have hI_ε_nonneg : 0 ≤ ∫ s in (t₀ - ε)..t₀, ‖S.f s (x s) v - S.f s (x s) (u s)‖ :=
      intervalIntegral.integral_nonneg (by linarith : t₀ - ε ≤ t₀) fun _ _ ↦ norm_nonneg _
    have hsub_v : ∀ τ ∈ Icc (t₀ - ε) t₀,
        x_ε τ - x τ = ∫ s in (t₀ - ε)..τ, (S.f s (x_ε s) v - S.f s (x s) (u s)) := by
      intro τ hτ
      have h1 := state_sub_eq_intervalIntegral S x₀ hne_ε (by linarith) hτ.1 (hτ.2.trans ht₀.2)
      have h2 := state_sub_eq_intervalIntegral S x₀ hu (by linarith) hτ.1 (hτ.2.trans ht₀.2)
      have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        (((S.isCaratheodoryLipschitzOn hne_ε).integrableOn_comp
          (S.continuousOn_state x₀ hne_ε)).mono_set
            (Icc_subset_Icc (by linarith) (hτ.2.trans ht₀.2)))
      have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        (((S.isCaratheodoryLipschitzOn hu).integrableOn_comp hx_cont).mono_set
          (Icc_subset_Icc (by linarith) (hτ.2.trans ht₀.2)))
      have hdiff : x_ε τ - x τ = ∫ s in (t₀ - ε)..τ,
          (S.f s (x_ε s) (needleControl u t₀ ε v s) - S.f s (x s) (u s)) := by
        calc x_ε τ - x τ
          _ = (x_ε τ - x_ε (t₀ - ε)) - (x τ - x (t₀ - ε)) := by rw [h_bef]; abel
          _ = _ := by rw [h1, h2, ← intervalIntegral.integral_sub hi1 hi2]
      rw [hdiff]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      have hs_mem : s ∈ Ioc (t₀ - ε) τ := uIoc_of_le hτ.1 ▸ hs
      have hs_ioc : s ∈ Ioc (t₀ - ε) t₀ := ⟨hs_mem.1, hs_mem.2.trans hτ.2⟩
      simp [needleControl, hs_ioc]
    have hpre_bd : ∀ t ∈ Icc (t₀ - ε) t₀, ‖x_ε t - x t‖ ≤ M₁ * ε := by
      intro t ht
      have hgron : ∀ τ ∈ Icc (t₀ - ε) t₀, ‖x_ε τ - x τ‖ ≤
          (∫ s in (t₀ - ε)..t₀, ‖S.f s (x s) v - S.f s (x s) (u s)‖) +
            ∫ s in (t₀ - ε)..τ, S.k s * ‖x_ε s - x s‖ := by
        intro τ hτ
        have hcont_sub : ContinuousOn (fun s ↦ ‖x_ε s - x s‖) (Icc (t₀ - ε) t₀) :=
          ((S.continuousOn_state x₀ hne_ε).sub hx_cont).norm.mono
            (Icc_subset_Icc (by linarith) ht₀.2)
        have h_diff_k_int : IntervalIntegrable (fun s ↦ S.k s * ‖x_ε s - x s‖)
            volume (t₀ - ε) τ := by
          obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_sub
          have hi : IntegrableOn (fun s ↦ S.k s * ‖x_ε s - x s‖) (Icc (t₀ - ε) t₀) := by
            refine (hk_sub.mul_const K).mono'
              (hk_sub.aestronglyMeasurable.mul
                (hcont_sub.aestronglyMeasurable measurableSet_Icc)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc,
              ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc (by linarith) ht₀.2) S.hk_nn]
              with s hs hsk
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hsk (norm_nonneg _))]
            exact mul_le_mul_of_nonneg_left (by simpa using hK s hs) hsk
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
            (hi.mono_set (Icc_subset_Icc_right hτ.2))
        have hdiff_norm_r : IntegrableOn (fun s ↦ ‖S.f s (x s) v - S.f s (x s) (u s)‖)
            (Icc (t₀ - r) t₀) := hdiff_int_r.norm
        have h_diff_f_int : IntervalIntegrable
            (fun s ↦ ‖S.f s (x s) v - S.f s (x s) (u s)‖) volume (t₀ - ε) τ :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
            (hdiff_norm_r.mono_set (Icc_subset_Icc (by linarith) hτ.2))
        have hnorm_τ : ‖x_ε τ - x τ‖ ≤ ∫ s in (t₀ - ε)..τ,
            (S.k s * ‖x_ε s - x s‖ + ‖S.f s (x s) v - S.f s (x s) (u s)‖) := by
          rw [hsub_v τ hτ]
          refine intervalIntegral.norm_integral_le_of_norm_le hτ.1 ?_
            (h_diff_k_int.add h_diff_f_int)
          filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
            (ae_restrict_of_ae_restrict_of_subset
              ((Ioc_subset_Ioc (by linarith : t₀ - r ≤ t₀ - ε) hτ.2).trans Ioc_subset_Icc_self)
              hv_lip_r)]
            with s hs_lip hs
          calc ‖S.f s (x_ε s) v - S.f s (x s) (u s)‖
            _ ≤ ‖S.f s (x_ε s) v - S.f s (x s) v‖ + ‖S.f s (x s) v - S.f s (x s) (u s)‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ S.k s * ‖x_ε s - x s‖ + ‖S.f s (x s) v - S.f s (x s) (u s)‖ :=
                add_le_add (hs_lip hs (x_ε s) (x s)) le_rfl
        refine hnorm_τ.trans ?_
        rw [intervalIntegral.integral_add h_diff_k_int h_diff_f_int]
        have hmono_jump : (∫ s in (t₀ - ε)..τ, ‖S.f s (x s) v - S.f s (x s) (u s)‖) ≤
            ∫ s in (t₀ - ε)..t₀, ‖S.f s (x s) v - S.f s (x s) (u s)‖ := by
          refine intervalIntegral.integral_mono_interval le_rfl hτ.1 hτ.2
            (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : t₀ - ε ≤ t₀)).mpr
            (hdiff_norm_r.mono_set (Icc_subset_Icc (by linarith : t₀ - r ≤ t₀ - ε) le_rfl))
        linarith
      have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
        (((S.continuousOn_state x₀ hne_ε).sub hx_cont).norm.mono
          (Icc_subset_Icc (by linarith) ht₀.2))
        hk_sub (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc (by linarith) ht₀.2) S.hk_nn)
        hgron t ht
      have hexp_le : Real.exp (∫ s in (t₀ - ε)..t, S.k s) ≤ E_k := by
        refine Real.exp_le_exp.mpr ?_
        refine intervalIntegral.integral_mono_interval (by linarith) ht.1 (ht.2.trans ht₀.2)
          (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self S.hk_nn) ?_
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr S.hk_int
      refine hres.trans ?_
      calc (∫ s in (t₀ - ε)..t₀, ‖S.f s (x s) v - S.f s (x s) (u s)‖) *
            Real.exp (∫ s in (t₀ - ε)..t, S.k s)
        _ ≤ (C * ε) * E_k := mul_le_mul hC_ε hexp_le (Real.exp_pos _).le
            (hI_ε_nonneg.trans hC_ε)
        _ ≤ (max C 1 * ε) * E_k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hε_pos.le)
              (Real.exp_pos _).le
        _ = M₁ * ε := by dsimp [M₁]; ring
    refine ⟨hε_pos, hε_lt, hpre_bd, fun t ht ↦ ?_⟩
    rcases le_total t t₀ with hle | hle
    · exact (hpre_bd t ⟨ht.1, hle⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε_pos.le)
    · have ht0_bd := hpre_bd t₀ ⟨by linarith, le_rfl⟩
      have hk_post : IntegrableOn S.k (Icc t₀ S.b) :=
        S.hk_int.mono_set (Icc_subset_Icc_left ht₀.1.le)
      have hpost_gron : ∀ τ ∈ Icc t₀ S.b, ‖x_ε τ - x τ‖ ≤
          (M₁ * ε) + ∫ s in t₀..τ, S.k s * ‖x_ε s - x s‖ := by
        intro τ hτ
        have h1 := state_sub_eq_intervalIntegral S x₀ hne_ε ht₀.1.le hτ.1 hτ.2
        have h2 := state_sub_eq_intervalIntegral S x₀ hu ht₀.1.le hτ.1 hτ.2
        have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
          (((S.isCaratheodoryLipschitzOn hne_ε).integrableOn_comp
            (S.continuousOn_state x₀ hne_ε)).mono_set (Icc_subset_Icc ht₀.1.le hτ.2))
        have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
          (((S.isCaratheodoryLipschitzOn hu).integrableOn_comp hx_cont).mono_set
            (Icc_subset_Icc ht₀.1.le hτ.2))
        have heq_τ : x_ε τ - x τ = (x_ε t₀ - x t₀) +
            ∫ s in t₀..τ, (S.f s (x_ε s) (u s) - S.f s (x s) (u s)) := by
          have hdiff : x_ε τ - x τ = (x_ε t₀ - x t₀) + ∫ s in t₀..τ,
              (S.f s (x_ε s) (needleControl u t₀ ε v s) - S.f s (x s) (u s)) := by
            calc x_ε τ - x τ
              _ = (x_ε t₀ - x t₀) + ((x_ε τ - x_ε t₀) - (x τ - x t₀)) := by abel
              _ = _ := by rw [h1, h2, ← intervalIntegral.integral_sub hi1 hi2]
          rw [hdiff]; congr 1
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
          have hs_mem : s ∈ Ioc t₀ τ := uIoc_of_le hτ.1 ▸ hs
          have hs_not : s ∉ Ioc (t₀ - ε) t₀ := fun h ↦ by linarith [hs_mem.1, h.2]
          simp [needleControl, hs_not]
        have hcont_sub : ContinuousOn (fun s ↦ ‖x_ε s - x s‖) (Icc t₀ S.b) :=
          ((S.continuousOn_state x₀ hne_ε).sub hx_cont).norm.mono (Icc_subset_Icc_left ht₀.1.le)
        have h_diff_k_int : IntervalIntegrable (fun s ↦ S.k s * ‖x_ε s - x s‖) volume t₀ τ := by
          obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_sub
          have hi : IntegrableOn (fun s ↦ S.k s * ‖x_ε s - x s‖) (Icc t₀ S.b) := by
            refine (hk_post.mul_const K).mono'
              (hk_post.aestronglyMeasurable.mul
                (hcont_sub.aestronglyMeasurable measurableSet_Icc)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc,
              ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₀.1.le) S.hk_nn]
              with s hs hsk
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hsk (norm_nonneg _))]
            exact mul_le_mul_of_nonneg_left (by simpa using hK s hs) hsk
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
            (hi.mono_set (Icc_subset_Icc_right hτ.2))
        have hnorm_τ : ‖x_ε τ - x τ‖ ≤
            ‖x_ε t₀ - x t₀‖ + ∫ s in t₀..τ, S.k s * ‖x_ε s - x s‖ := by
          rw [heq_τ]
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          refine intervalIntegral.norm_integral_le_of_norm_le hτ.1 ?_ h_diff_k_int
          filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp <|
            ae_restrict_of_ae_restrict_of_subset
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₀.1.le hτ.2)) S.hf_lip,
            (ae_restrict_iff' measurableSet_Ioc).mp <|
            ae_restrict_of_ae_restrict_of_subset
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₀.1.le hτ.2)) hu.2]
            with s hsl hsu hs
          exact hsl hs (u s) (hsu hs) (x_ε s) (x s)
        exact hnorm_τ.trans (add_le_add ht0_bd le_rfl)
      have hres_post := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
        (((S.continuousOn_state x₀ hne_ε).sub hx_cont).norm.mono (Icc_subset_Icc_left ht₀.1.le))
        hk_post (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₀.1.le) S.hk_nn)
        hpost_gron t ⟨hle, ht.2⟩
      have hexp_le : Real.exp (∫ s in t₀..t, S.k s) ≤ E_k := by
        refine Real.exp_le_exp.mpr ?_
        refine intervalIntegral.integral_mono_interval ht₀.1.le hle ht.2
          (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self S.hk_nn)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr S.hk_int)
      refine hres_post.trans ?_
      calc (M₁ * ε) * Real.exp (∫ s in t₀..t, S.k s)
        _ ≤ (M₁ * ε) * E_k := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hM₁_pos.le hε_pos.le)
        _ = (M₁ * E_k) * ε := by ring
        _ ≤ M_all * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε_pos.le
  have ht0_tendsto : Tendsto (fun ε ↦ ε⁻¹ • (x_pert ε t₀ - x t₀)) (𝓝[>] 0) (𝓝 δx₀) := by
    have hk_lim := tendsto_intervalIntegral_sub_left_zero (c := S.a) hr har
      (S.hk_int.mono_set (Icc_subset_Icc_right ht₀.2))
    have hrem_zero : Tendsto
        (fun ε ↦ ε⁻¹ • (x_pert ε t₀ - x t₀) -
          ε⁻¹ • ∫ s in (t₀ - ε)..t₀, (S.f s (x s) v - S.f s (x s) (u s)))
        (𝓝[>] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      have h_int_lt :=
        (hk_lim.const_mul M₁).eventually (gt_mem_nhds (by simpa [mul_zero] using hη))
      filter_upwards [hbound_pre, h_int_lt] with ε ⟨hε_pos, hε_lt, hpre_bd, _⟩ hk_ε
      have hε : 0 < ε ∧ ε < r := ⟨hε_pos, hε_lt⟩
      let hne_ε := needle_admissible_of_lt S hu har ht₀.2 hε_lt hv_ad
      let x_ε := S.state x₀ hne_ε
      have hx_pert_eq : x_pert ε = x_ε := by ext t; simp [x_pert, hε, x_ε]
      rw [hx_pert_eq]
      have h_bef : x_ε (t₀ - ε) = x (t₀ - ε) :=
        S.controlToState_needle_eqOn_before x₀ hu t₀ ε
          (fun t ht ↦ hv_ad t ⟨by linarith [ht.2.1], ht.2.2⟩) hne_ε
          ⟨by linarith, le_min (by linarith [ht₀.2]) le_rfl⟩
      have h1 := state_sub_eq_intervalIntegral S x₀ hne_ε
        (by linarith) (by linarith : t₀ - ε ≤ t₀) ht₀.2
      have h2 := state_sub_eq_intervalIntegral S x₀ hu
        (by linarith) (by linarith : t₀ - ε ≤ t₀) ht₀.2
      have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : t₀ - ε ≤ t₀)).mpr
        (((S.isCaratheodoryLipschitzOn hne_ε).integrableOn_comp
          (S.continuousOn_state x₀ hne_ε)).mono_set (Icc_subset_Icc (by linarith) ht₀.2))
      have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : t₀ - ε ≤ t₀)).mpr
        (((S.isCaratheodoryLipschitzOn hu).integrableOn_comp hx_cont).mono_set
          (Icc_subset_Icc (by linarith) ht₀.2))
      have heq_t0 : x_ε t₀ - x t₀ =
          ∫ s in (t₀ - ε)..t₀, (S.f s (x_ε s) v - S.f s (x s) (u s)) := by
        have hdiff : x_ε t₀ - x t₀ = ∫ s in (t₀ - ε)..t₀,
            (S.f s (x_ε s) (needleControl u t₀ ε v s) - S.f s (x s) (u s)) := by
          calc x_ε t₀ - x t₀
            _ = (x_ε t₀ - x_ε (t₀ - ε)) - (x t₀ - x (t₀ - ε)) := by rw [h_bef]; abel
            _ = _ := by rw [h1, h2, ← intervalIntegral.integral_sub hi1 hi2]
        rw [hdiff]
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        have hs_mem : s ∈ Ioc (t₀ - ε) t₀ := uIoc_of_le (by linarith : t₀ - ε ≤ t₀) ▸ hs
        simp [needleControl, hs_mem]
      have hi_vε : IntervalIntegrable (fun s ↦ S.f s (x_ε s) v) volume (t₀ - ε) t₀ := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : t₀ - ε ≤ t₀)).mpr ?_
        have h_ioc : IntegrableOn (fun s ↦ S.f s (x_ε s) v) (Ioc (t₀ - ε) t₀) := by
          refine (((S.isCaratheodoryLipschitzOn hne_ε).integrableOn_comp
            (S.continuousOn_state x₀ hne_ε)).mono_set
              ((Ioc_subset_Icc_self : Ioc (t₀ - ε) t₀ ⊆ Icc (t₀ - ε) t₀).trans
                (Icc_subset_Icc (by linarith : S.a ≤ t₀ - ε) ht₀.2))).congr_fun
              ?_ measurableSet_Ioc
          intro s hs; simp [needleControl, hs]; rfl
        exact h_ioc.congr_set_ae Ioc_ae_eq_Icc.symm
      have hi_v0 : IntervalIntegrable (fun s ↦ S.f s (x s) v) volume (t₀ - ε) t₀ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : t₀ - ε ≤ t₀)).mpr
          (hfv_int_r.mono_set (Icc_subset_Icc (by linarith : t₀ - r ≤ t₀ - ε) le_rfl))
      have hi_u0 : IntervalIntegrable (fun s ↦ S.f s (x s) (u s)) volume (t₀ - ε) t₀ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : t₀ - ε ≤ t₀)).mpr
          (hfu_int_r.mono_set (Icc_subset_Icc (by linarith : t₀ - r ≤ t₀ - ε) le_rfl))
      have hdiff_split : (x_ε t₀ - x t₀) -
          ∫ s in (t₀ - ε)..t₀, (S.f s (x s) v - S.f s (x s) (u s)) =
          ∫ s in (t₀ - ε)..t₀, (S.f s (x_ε s) v - S.f s (x s) v) := by
        rw [heq_t0, ← intervalIntegral.integral_sub (hi_vε.sub hi_u0) (hi_v0.sub hi_u0)]
        refine intervalIntegral.integral_congr fun _ _ ↦ by abel
      rw [dist_zero_right, ← smul_sub, hdiff_split, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hε_pos.le)]
      have hk_ε_int : IntervalIntegrable S.k volume (t₀ - ε) t₀ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : t₀ - ε ≤ t₀)).mpr
          (S.hk_int.mono_set (Icc_subset_Icc (by linarith) ht₀.2))
      have h_int_k : IntervalIntegrable (fun s ↦ S.k s * (M₁ * ε)) volume (t₀ - ε) t₀ :=
        hk_ε_int.mul_const (M₁ * ε)
      have hnorm_diff : ‖∫ s in (t₀ - ε)..t₀, (S.f s (x_ε s) v - S.f s (x s) v)‖ ≤
          (M₁ * ε) * ∫ s in (t₀ - ε)..t₀, S.k s := by
        refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith : t₀ - ε ≤ t₀)
          ?_ h_int_k).trans_eq ?_
        · have hv_sub := ae_restrict_of_ae_restrict_of_subset
            ((Ioc_subset_Ioc (by linarith : t₀ - r ≤ t₀ - ε) le_rfl).trans Ioc_subset_Icc_self)
            hv_lip_r
          have hk_sub' := ae_restrict_of_ae_restrict_of_subset
            ((Ioc_subset_Ioc (by linarith : S.a ≤ t₀ - ε) ht₀.2).trans Ioc_subset_Icc_self)
            S.hk_nn
          filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hv_sub,
            (ae_restrict_iff' measurableSet_Ioc).mp hk_sub'] with s hsl hsk hs
          have hs_mem : s ∈ Icc (t₀ - ε) t₀ := Ioc_subset_Icc_self hs
          have hns : ‖x_ε s - x s‖ ≤ M₁ * ε := by
            have := hpre_bd s hs_mem; rwa [hx_pert_eq] at this
          exact (hsl hs (x_ε s) (x s)).trans (mul_le_mul_of_nonneg_left hns (hsk hs))
        · rw [intervalIntegral.integral_mul_const]; ring
      calc ε⁻¹ * ‖∫ s in (t₀ - ε)..t₀, (S.f s (x_ε s) v - S.f s (x s) v)‖
        _ ≤ ε⁻¹ * ((M₁ * ε) * ∫ s in (t₀ - ε)..t₀, S.k s) :=
            mul_le_mul_of_nonneg_left hnorm_diff (inv_nonneg.mpr hε_pos.le)
        _ = M₁ * ∫ s in (t₀ - ε)..t₀, S.k s := by
            field_simp [hε_pos.ne']
        _ < η := hk_ε
    have hjump' : Tendsto (fun ε ↦ ε⁻¹ • ∫ s in (t₀ - ε)..t₀,
        (S.f s (x s) v - S.f s (x s) (u s))) (𝓝[>] 0) (𝓝 δx₀) := hjump
    simpa only [sub_add_cancel, zero_add] using hrem_zero.add hjump'
  refine ⟨⟨M_all, hM_all_pos, ?_⟩, ?_⟩
  · filter_upwards [hbound_pre] with ε ⟨h1, h2, _, h4⟩
    exact ⟨h1, h2, h4⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro tol htol
    let E_A : ℝ := Real.exp (∫ s in t₀..S.b, ‖A s‖)
    have hE_A_pos : 0 < E_A := Real.exp_pos _
    have hE_A_ge : 1 ≤ E_A := Real.one_le_exp_iff.mpr <|
      intervalIntegral.integral_nonneg ht₀.2 fun _ _ ↦ norm_nonneg _
    let η : ℝ := tol / (2 * M_all * ((S.b - t₀) + 1) * E_A)
    have hη_pos : 0 < η := by
      have : 0 < S.b - t₀ + 1 := by linarith [ht₀.2]
      positivity
    obtain ⟨δ, hδ_pos, hδ_tay⟩ := hf_taylor η hη_pos
    have ht0_small : ∀ᶠ ε in 𝓝[>] 0,
        ‖ε⁻¹ • (x_pert ε t₀ - x t₀) - δx₀‖ < tol / (2 * E_A) := by
      have hr_tol : 0 < tol / (2 * E_A) := by positivity
      filter_upwards [ht0_tendsto.eventually (Metric.ball_mem_nhds δx₀ hr_tol)] with ε hε
      rw [dist_eq_norm] at hε
      exact hε
    filter_upwards [hbound_pre, Ioo_mem_nhdsGT (div_pos hδ_pos hM_all_pos), ht0_small]
      with ε ⟨hε_pos, hε_lt, _, hall_bd⟩ ⟨_, hε_δ⟩ ht0_err
    have hε : 0 < ε ∧ ε < r := ⟨hε_pos, hε_lt⟩
    let hne_ε := needle_admissible_of_lt S hu har ht₀.2 hε_lt hv_ad
    let x_ε := S.state x₀ hne_ε
    have hx_pert_eq : x_pert ε = x_ε := by ext t; simp [x_pert, hε, x_ε]
    rw [hx_pert_eq] at hall_bd ht0_err
    let y_ε : ℝ → E := fun t ↦ ε⁻¹ • (x_ε t - x t) - δx t
    have hy_cont : ContinuousOn y_ε (Icc t₀ S.b) :=
      ((((S.continuousOn_state x₀ hne_ε).sub hx_cont).const_smul ε⁻¹).mono
        (Icc_subset_Icc_left ht₀.1.le)).sub hδx_cont
    have hAnorm_post : IntegrableOn (fun s ↦ ‖A s‖) (Icc t₀ S.b) :=
      hAnorm.mono_set (Icc_subset_Icc_left ht₀.1.le)
    have hA_post : AEStronglyMeasurable A (volume.restrict (Icc t₀ S.b)) :=
      hA.mono_set (Icc_subset_Icc_left ht₀.1.le)
    have hMε_le : M_all * ε ≤ δ := by
      have := (lt_div_iff₀ hM_all_pos).mp hε_δ
      linarith [mul_comm ε M_all]
    have hAδ_int : IntegrableOn (fun s ↦ A s (δx s)) (Icc t₀ S.b) := by
      have hlin := ODE.isCaratheodoryLipschitzOn_linear ht₀.2 hA_post hAnorm_post
        (integrableOn_zero : IntegrableOn (fun _ ↦ (0 : E)) (Icc t₀ S.b) volume)
      simpa only [add_zero] using hlin.integrableOn_comp hδx_cont
    have hy_gron : ∀ t ∈ Icc t₀ S.b, ‖y_ε t‖ ≤
        (‖ε⁻¹ • (x_ε t₀ - x t₀) - δx₀‖ + η * M_all * (S.b - t₀)) *
          Real.exp (∫ s in t₀..t, ‖A s‖) := by
      refine ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hy_cont.norm hAnorm_post
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      intro τ hτ
      have h1 := state_sub_eq_intervalIntegral S x₀ hne_ε ht₀.1.le hτ.1 hτ.2
      have h2 := state_sub_eq_intervalIntegral S x₀ hu ht₀.1.le hτ.1 hτ.2
      have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        (((S.isCaratheodoryLipschitzOn hne_ε).integrableOn_comp
          (S.continuousOn_state x₀ hne_ε)).mono_set (Icc_subset_Icc ht₀.1.le hτ.2))
      have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        (((S.isCaratheodoryLipschitzOn hu).integrableOn_comp hx_cont).mono_set
          (Icc_subset_Icc ht₀.1.le hτ.2))
      have hi_u : IntervalIntegrable (fun s ↦ S.f s (x_ε s) (u s) - S.f s (x s) (u s))
          volume t₀ τ := by
        refine IntervalIntegrable.congr_ae (hi1.sub hi2) ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        refine Eventually.of_forall fun s hs ↦ ?_
        have hs_mem : s ∈ Ioc t₀ τ := uIoc_of_le hτ.1 ▸ hs
        have hs_not : s ∉ Ioc (t₀ - ε) t₀ := fun h ↦ by linarith [hs_mem.1, h.2]
        simp [needleControl, hs_not]; rfl
      have hA_int_δ : IntervalIntegrable (fun s ↦ A s (δx s)) volume t₀ τ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
          (hAδ_int.mono_set (Icc_subset_Icc_right hτ.2))
      have heq_y : y_ε τ = (ε⁻¹ • (x_ε t₀ - x t₀) - δx₀) +
          ∫ s in t₀..τ, (ε⁻¹ • (S.f s (x_ε s) (u s) - S.f s (x s) (u s)) - A s (δx s)) := by
        have hx_smul : ε⁻¹ • (x_ε τ - x τ) = ε⁻¹ • (x_ε t₀ - x t₀) +
            ∫ s in t₀..τ, ε⁻¹ • (S.f s (x_ε s) (u s) - S.f s (x s) (u s)) := by
          have hdiff : x_ε τ - x τ = (x_ε t₀ - x t₀) +
              ∫ s in t₀..τ, (S.f s (x_ε s) (u s) - S.f s (x s) (u s)) := by
            have hraw : (x_ε τ - x_ε t₀) - (x τ - x t₀) =
                ∫ s in t₀..τ, (S.f s (x_ε s) (needleControl u t₀ ε v s) - S.f s (x s) (u s)) := by
              rw [h1, h2, ← intervalIntegral.integral_sub hi1 hi2]
            have hcongr : (∫ s in t₀..τ,
                (S.f s (x_ε s) (needleControl u t₀ ε v s) - S.f s (x s) (u s))) =
                ∫ s in t₀..τ, (S.f s (x_ε s) (u s) - S.f s (x s) (u s)) :=
              intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
                have hs_mem : s ∈ Ioc t₀ τ := uIoc_of_le hτ.1 ▸ hs
                have hs_not : s ∉ Ioc (t₀ - ε) t₀ := fun h ↦ by linarith [hs_mem.1, h.2]
                simp [needleControl, hs_not])
            rw [← hcongr, ← hraw]; abel
          rw [hdiff, smul_add, intervalIntegral.integral_smul]
        rw [show y_ε τ = ε⁻¹ • (x_ε τ - x τ) - δx τ from rfl, hx_smul, hδx_sol τ hτ]
        have heq_alg :
            (ε⁻¹ • (x_ε t₀ - x t₀) +
                ∫ s in t₀..τ, ε⁻¹ • (S.f s (x_ε s) (u s) - S.f s (x s) (u s))) -
              (δx₀ + ∫ s in t₀..τ, A s (δx s)) =
              (ε⁻¹ • (x_ε t₀ - x t₀) - δx₀) +
                ((∫ s in t₀..τ, ε⁻¹ • (S.f s (x_ε s) (u s) - S.f s (x s) (u s))) -
                  ∫ s in t₀..τ, A s (δx s)) := by abel
        rw [heq_alg]
        congr 1
        exact (intervalIntegral.integral_sub (hi_u.smul ε⁻¹) hA_int_δ).symm
      have h_int_bd : IntervalIntegrable (fun s ↦ ‖A s‖ * ‖y_ε s‖ + η * M_all) volume t₀ τ := by
        obtain ⟨Ky, hKy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont.norm
        have hAy_norm : IntegrableOn (fun s ↦ ‖A s‖ * ‖y_ε s‖) (Icc t₀ S.b) := by
          refine (hAnorm_post.mul_const Ky).mono'
            (hAnorm_post.aestronglyMeasurable.mul
              (hy_cont.norm.aestronglyMeasurable measurableSet_Icc)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_left (by simpa using hKy s hs) (norm_nonneg _)
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
          ((hAy_norm.mono_set (Icc_subset_Icc_right hτ.2)).add
            (integrableOn_const (hs := measure_Icc_lt_top.ne)))
      have h_ae_pt : ∀ᵐ s ∂volume.restrict (Ioc t₀ τ),
          ‖ε⁻¹ • (S.f s (x_ε s) (u s) - S.f s (x s) (u s)) - A s (δx s)‖ ≤
            ‖A s‖ * ‖y_ε s‖ + η * M_all := by
        have htay_sub := ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hτ.2)) hδ_tay
        filter_upwards [htay_sub, ae_restrict_mem measurableSet_Ioc] with s hs_tay hs_mem
        have hsI : s ∈ Icc (t₀ - ε) S.b := ⟨by linarith [hs_mem.1], hs_mem.2.trans hτ.2⟩
        have h_x_bd : ‖x_ε s - x s‖ ≤ M_all * ε := hall_bd s hsI
        have h_tay := hs_tay (x_ε s) (h_x_bd.trans hMε_le)
        have h_split : ε⁻¹ • (S.f s (x_ε s) (u s) - S.f s (x s) (u s)) - A s (δx s) =
            A s (y_ε s) + ε⁻¹ • (S.f s (x_ε s) (u s) - S.f s (x s) (u s) - A s (x_ε s - x s)) := by
          have hA_eq : A s (y_ε s) = ε⁻¹ • A s (x_ε s - x s) - A s (δx s) := by
            simp only [y_ε, map_sub, map_smul]
          rw [hA_eq]; simp only [smul_sub]; abel
        rw [h_split]
        refine (norm_add_le _ _).trans (add_le_add ((A s).le_opNorm (y_ε s)) ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hε_pos.le)]
        calc ε⁻¹ * ‖S.f s (x_ε s) (u s) - S.f s (x s) (u s) - A s (x_ε s - x s)‖
          _ ≤ ε⁻¹ * (η * ‖x_ε s - x s‖) :=
              mul_le_mul_of_nonneg_left h_tay (inv_nonneg.mpr hε_pos.le)
          _ ≤ ε⁻¹ * (η * (M_all * ε)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_x_bd hη_pos.le)
                (inv_nonneg.mpr hε_pos.le)
          _ = η * M_all := by
              field_simp [hε_pos.ne']
      have h_int_mono := intervalIntegral.norm_integral_le_of_norm_le hτ.1
        ((ae_restrict_iff' measurableSet_Ioc).mp h_ae_pt) h_int_bd
      have hy_norm : ‖y_ε τ‖ ≤ ‖ε⁻¹ • (x_ε t₀ - x t₀) - δx₀‖ +
          ∫ s in t₀..τ, (‖A s‖ * ‖y_ε s‖ + η * M_all) := by
        rw [heq_y]
        exact (norm_add_le _ _).trans (add_le_add le_rfl h_int_mono)
      have h_int_A : IntervalIntegrable (fun s ↦ ‖A s‖ * ‖y_ε s‖) volume t₀ τ := by
        obtain ⟨Ky, hKy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont.norm
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr ?_
        have hi : IntegrableOn (fun s ↦ ‖A s‖ * ‖y_ε s‖) (Icc t₀ S.b) := by
          refine (hAnorm_post.mul_const Ky).mono'
            (hAnorm_post.aestronglyMeasurable.mul
              (hy_cont.norm.aestronglyMeasurable measurableSet_Icc)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_left (by simpa using hKy s hs) (norm_nonneg _)
        exact hi.mono_set (Icc_subset_Icc_right hτ.2)
      rw [intervalIntegral.integral_add h_int_A (intervalIntegrable_const (c := η * M_all)),
        intervalIntegral.integral_const, smul_eq_mul] at hy_norm
      have h_le_b : (τ - t₀) * (η * M_all) ≤ η * M_all * (S.b - t₀) := by
        rw [mul_comm (τ - t₀)]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right hτ.2 t₀)
          (mul_nonneg hη_pos.le hM_all_pos.le)
      linarith
    intro t ht
    have h_exp_le : Real.exp (∫ s in t₀..t, ‖A s‖) ≤ E_A := by
      refine Real.exp_le_exp.mpr ?_
      exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.2).mpr hAnorm_post)
    have h_term1 : ‖ε⁻¹ • (x_ε t₀ - x t₀) - δx₀‖ * E_A < tol / 2 := by
      calc ‖ε⁻¹ • (x_ε t₀ - x t₀) - δx₀‖ * E_A
        _ < (tol / (2 * E_A)) * E_A := mul_lt_mul_of_pos_right ht0_err hE_A_pos
        _ = tol / 2 := by field_simp [hE_A_pos.ne']
    have h_term2 : η * M_all * (S.b - t₀) * E_A < tol / 2 := by
      dsimp only [η]
      have h_pos_den : 0 < S.b - t₀ + 1 := by linarith [ht₀.2]
      calc (tol / (2 * M_all * (S.b - t₀ + 1) * E_A)) * M_all * (S.b - t₀) * E_A
        _ = (tol / 2) * ((S.b - t₀) / (S.b - t₀ + 1)) := by
            field_simp [hM_all_pos.ne', hE_A_pos.ne', h_pos_den.ne']
        _ < (tol / 2) * 1 := mul_lt_mul_of_pos_left
            ((div_lt_one h_pos_den).mpr (by linarith)) (half_pos htol)
        _ = tol / 2 := mul_one _
    have hfin : ‖y_ε t‖ < tol := by
      calc ‖y_ε t‖
        _ ≤ (‖ε⁻¹ • (x_ε t₀ - x t₀) - δx₀‖ + η * M_all * (S.b - t₀)) *
              Real.exp (∫ s in t₀..t, ‖A s‖) := hy_gron t ht
        _ ≤ (‖ε⁻¹ • (x_ε t₀ - x t₀) - δx₀‖ + η * M_all * (S.b - t₀)) * E_A :=
            mul_le_mul_of_nonneg_left h_exp_le
              (add_nonneg (norm_nonneg _)
                (mul_nonneg (mul_nonneg hη_pos.le hM_all_pos.le) (sub_nonneg.mpr ht₀.2)))
        _ = ‖ε⁻¹ • (x_ε t₀ - x t₀) - δx₀‖ * E_A + η * M_all * (S.b - t₀) * E_A := by ring
        _ < tol / 2 + tol / 2 := add_lt_add h_term1 h_term2
        _ = tol := add_halves tol
    split_ifs
    rw [dist_eq_norm, norm_sub_rev]
    exact hfin

/-- **13.14 First-order needle variation asymptotics for Carathéodory systems.**
Along an admissible trajectory `x = S.state x₀ hu` of a Carathéodory ODE with linearized Jacobian
`A` satisfying the uniform Taylor remainder `hf_taylor`, a needle variation of width `ε → 0⁺`
jumping to `v` at `t₀ ∈ (S.a, S.b]` satisfies `ε⁻¹ • (x_ε t - x t) → δx t` uniformly on `[t₀, S.b]`,
where `δx` solves `δx t = δx₀ + ∫ s in t₀..t, A s (δx s)`. -/
@[main_result, folklore]
theorem needle_variation_tendsto
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace U]
    (S : ControlledCaratheodorySystem E U) (x₀ : E) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    {t₀ r : ℝ} (ht₀ : t₀ ∈ Ioc S.a S.b) (hr : 0 < r) (har : S.a ≤ t₀ - r)
    {v : U} (hv_ad : ∀ t ∈ Ioc (t₀ - r) t₀, v ∈ S.admissible t)
    {A : ℝ → E →L[ℝ] E} (hA : AEStronglyMeasurable A (volume.restrict (Icc S.a S.b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc S.a S.b))
    (hf_taylor : ∀ η > 0, ∃ δ > 0, ∀ᵐ s ∂volume.restrict (Icc t₀ S.b), ∀ y,
      ‖y - S.state x₀ hu s‖ ≤ δ →
        ‖S.f s y (u s) - S.f s (S.state x₀ hu s) (u s) - A s (y - S.state x₀ hu s)‖ ≤
          η * ‖y - S.state x₀ hu s‖)
    {δx₀ : E}
    (hjump : Tendsto (fun ε ↦ ε⁻¹ • ∫ s in (t₀ - ε)..t₀,
      (S.f s (S.state x₀ hu s) v - S.f s (S.state x₀ hu s) (u s))) (𝓝[>] 0) (𝓝 δx₀))
    (hjump_norm : ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] 0,
      ∫ s in (t₀ - ε)..t₀, ‖S.f s (S.state x₀ hu s) v - S.f s (S.state x₀ hu s) (u s)‖ ≤ C * ε)
    {δx : ℝ → E} (hδx_cont : ContinuousOn δx (Icc t₀ S.b))
    (hδx_sol : ∀ t ∈ Icc t₀ S.b, δx t = δx₀ + ∫ s in t₀..t, A s (δx s)) :
    TendstoUniformlyOn
      (fun ε t ↦ if hε : 0 < ε ∧ ε < r then
        ε⁻¹ • (S.state x₀ (needle_admissible_of_lt S hu har ht₀.2 hε.2 hv_ad) t -
          S.state x₀ hu t)
        else 0)
      δx (𝓝[>] 0) (Icc t₀ S.b) := by
  have h_est := (needle_variation_estimates S x₀ hu ht₀ hr har hv_ad hA hAnorm hf_taylor
    hjump hjump_norm hδx_cont hδx_sol).2
  refine h_est.congr ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  intro t _
  by_cases hε : 0 < ε ∧ ε < r
  · simp [hε]
  · simp [hε]

end NeedleVariation

end OptimizationDynamics.OptimalControl
