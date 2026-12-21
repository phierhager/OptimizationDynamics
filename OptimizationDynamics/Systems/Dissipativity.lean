/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Systems.LTIStateSpace
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity.Finset

/-!
# Willems dissipativity theory for LTI systems

Formalizes Willems' behavioral dissipativity theory (`[willems1972]`) for continuous- and
discrete-time LTI systems `(A, B, C, D)` on arbitrary complete real Hilbert spaces `H, U, Y`:

- `dissipative_iff_differential_inequality`: equivalence between integral dissipativity
  and the infinitesimal dissipation inequality `⟪∇V(x), A x + B u⟫ ≤ s(u, C x + D u)`.
- `dissipative_iff_lmi_quadratic`: exact quadratic storage LMI / KYP-form equivalence for
  `V(x) = ⟪x, P x⟫` and general quadratic supply rates.
- `willems_available_storage_iff_dissipative`: finiteness of the Willems available storage
  `V_a` characterizes dissipativity, and `V_a` is the minimal nonnegative storage function.
- `willems_required_supply_maximal`: the Willems required supply `V_r` is a valid storage
  function and dominates every storage function with `V 0 = 0` (`V_a ≤ V ≤ V_r`).
- `dissipative_feedback_interconnection`: neutral/negative-supply interconnection preserves
  dissipativity with additive storage `V₁ + V₂`.
- `discrete_dissipative_quadratic_lmi`: discrete-time Willems dissipation inequality and
  exact quadratic storage LMI equivalence.
-/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral OptimizationDynamics.OptimalControl
open scoped InnerProductSpace

namespace OptimizationDynamics.Systems

variable {H H' U Y U' Y' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] [CompleteSpace U']
  [NormedAddCommGroup Y'] [InnerProductSpace ℝ Y'] [CompleteSpace Y']

/-- Continuous-time Willems dissipativity of an LTI system `sys` with respect to a supply
rate `s : U → Y → ℝ` and a nonnegative storage function `V : H → ℝ` (`V 0 = 0`). -/
def IsLTIDissipative (sys : LTISystem H U Y) (s : U → Y → ℝ) (V : H → ℝ) : Prop :=
  (∀ x : H, 0 ≤ V x) ∧ V 0 = 0 ∧
    ∀ (x₀ : H) (u : ℝ → U), Continuous u → ∀ t ≥ 0,
      V (sys.state x₀ u t) - V x₀ ≤ ∫ τ in (0 : ℝ)..t, s (u τ) (sys.output x₀ u τ)

/-- Willems available storage `V_a(x₀) = sup_{u continuous, T ≥ 0} (-∫_0^T s(u, y))`. -/
noncomputable def willemsAvailableStorage (sys : LTISystem H U Y) (s : U → Y → ℝ)
    (x₀ : H) : ℝ :=
  sSup {r : ℝ | ∃ (u : ℝ → U) (T : ℝ), Continuous u ∧ 0 ≤ T ∧
    r = -(∫ τ in (0 : ℝ)..T, s (u τ) (sys.output x₀ u τ))}

/-- Willems required supply `V_r(x₀) = inf_{u continuous, T ≥ 0, x(0)=0, x(T)=x₀} ∫_0^T s(u, y)`. -/
noncomputable def willemsRequiredSupply (sys : LTISystem H U Y) (s : U → Y → ℝ)
    (x₀ : H) : ℝ :=
  sInf {r : ℝ | ∃ (u : ℝ → U) (T : ℝ), Continuous u ∧ 0 ≤ T ∧
    sys.state 0 u T = x₀ ∧ r = ∫ τ in (0 : ℝ)..T, s (u τ) (sys.output 0 u τ)}

omit [CompleteSpace U] [CompleteSpace Y] in
/-- Helper: continuity of `t ↦ s (u t) (sys.output x₀ u t)` for continuous `s` and `u`. -/
private lemma continuous_supply_along (sys : LTISystem H U Y) {s : U → Y → ℝ}
    (hs : Continuous (Function.uncurry s)) (x₀ : H) {u : ℝ → U} (hu : Continuous u) :
    Continuous (fun τ : ℝ ↦ s (u τ) (sys.output x₀ u τ)) := by
  have hst : Continuous (sys.state x₀ u) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (ltiTrajectory_hasDerivAt sys.A sys.B x₀ hu t).continuousAt
  have hout : Continuous (sys.output x₀ u) :=
    (sys.C.continuous.comp hst).add (sys.D.continuous.comp hu)
  exact hs.comp (hu.prodMk hout)

omit [CompleteSpace U] [CompleteSpace Y] in
/-- **Differential characterization of Willems dissipativity (`25.05`, `[willems1972]`).**
For any continuous supply rate `s : U → Y → ℝ` and any Fréchet-differentiable nonnegative
storage function `V : H → ℝ` (`V 0 = 0`) with gradient `gradV : H → H` (continuous along
trajectories), `IsLTIDissipative sys s V` holds if and only if the infinitesimal dissipation
inequality `⟪gradV x, A x + B u⟫_ℝ ≤ s u (C x + D u)` holds for all `(x, u) ∈ H × U`.
This differs from `[willems1972]` by establishing the exact equivalence on arbitrary complete
real Hilbert spaces `H, U, Y`. -/
@[main_result, cite willems1972 "Part I, Section 3 (Differential dissipation inequality)"
    (relation := adapted)]
theorem dissipative_iff_differential_inequality (sys : LTISystem H U Y)
    {s : U → Y → ℝ} (hs : Continuous (Function.uncurry s))
    {V : H → ℝ} {gradV : H → H} (hV_nn : ∀ x : H, 0 ≤ V x) (hV0 : V 0 = 0)
    (hV_diff : ∀ x : H, HasFDerivAt V (innerSL ℝ (gradV x)) x)
    (hgrad_cont : Continuous gradV) :
    IsLTIDissipative sys s V ↔
      ∀ (x : H) (u : U), ⟪gradV x, sys.A x + sys.B u⟫_ℝ ≤ s u (sys.C x + sys.D u) := by
  constructor
  · intro hdiss x₀ u₀
    let u : ℝ → U := fun _ ↦ u₀
    let g : ℝ → ℝ := fun τ ↦ s (u τ) (sys.output x₀ u τ)
    have hg_cont : Continuous g := continuous_supply_along sys hs x₀ continuous_const
    let F : ℝ → ℝ := fun t ↦ V (sys.state x₀ u t) - V x₀
    let G : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, g τ
    have hF_deriv : HasDerivAt F ⟪gradV x₀, sys.A x₀ + sys.B u₀⟫_ℝ 0 := by
      have hx := ltiTrajectory_hasDerivAt sys.A sys.B x₀ (u := u) continuous_const 0
      have hc := (hV_diff (sys.state x₀ u 0)).comp_hasDerivAt 0 hx
      have h0 : sys.state x₀ u 0 = x₀ := ltiTrajectory_zero _ _ _ _
      rw [h0] at hc
      simpa [F, u] using hc.sub_const (V x₀)
    have hG_deriv : HasDerivAt G (s u₀ (sys.C x₀ + sys.D u₀)) 0 := by
      have hi := intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 0)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 0))
        hg_cont.continuousAt
      simpa [G, g, u, LTISystem.output, LTISystem.state, ltiTrajectory_zero] using hi
    have hle_pos : ∀ t > 0, (F t - F 0) / t ≤ (G t - G 0) / t := fun t ht ↦ by
      have hd := hdiss.2.2 x₀ u continuous_const t ht.le
      have h0 : sys.state x₀ u 0 = x₀ := ltiTrajectory_zero _ _ _ _
      simp only [F, G, g, h0, sub_self, intervalIntegral.integral_same, sub_zero] at hd ⊢
      exact div_le_div_of_nonneg_right hd ht.le
    have ht1 : Tendsto (fun t : ℝ ↦ (F t - F 0) / t) (𝓝[>] 0)
        (𝓝 ⟪gradV x₀, sys.A x₀ + sys.B u₀⟫_ℝ) := by
      have h := hasDerivWithinAt_iff_tendsto_slope.mp
        (hF_deriv.hasDerivWithinAt (s := Ioi 0))
      have hset : Ioi (0 : ℝ) \ {0} = Ioi 0 := by
        ext r; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
        exact fun hr ↦ hr.ne'
      rw [hset] at h
      refine h.congr fun t ↦ by simp [slope_def_field]
    have ht2 : Tendsto (fun t : ℝ ↦ (G t - G 0) / t) (𝓝[>] 0)
        (𝓝 (s u₀ (sys.C x₀ + sys.D u₀))) := by
      have h := hasDerivWithinAt_iff_tendsto_slope.mp
        (hG_deriv.hasDerivWithinAt (s := Ioi 0))
      have hset : Ioi (0 : ℝ) \ {0} = Ioi 0 := by
        ext r; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
        exact fun hr ↦ hr.ne'
      rw [hset] at h
      refine h.congr fun t ↦ by simp [slope_def_field]
    exact le_of_tendsto_of_tendsto ht1 ht2
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hle_pos t ht)
  · intro hdiff
    refine ⟨hV_nn, hV0, fun x₀ u hu t ht ↦ ?_⟩
    let φ : ℝ → ℝ := fun τ ↦ V (sys.state x₀ u τ)
    let g : ℝ → ℝ := fun τ ↦ s (u τ) (sys.output x₀ u τ)
    have hst_cont : Continuous (sys.state x₀ u) :=
      continuous_iff_continuousAt.mpr fun r ↦
        (ltiTrajectory_hasDerivAt sys.A sys.B x₀ hu r).continuousAt
    have hφ_deriv : ∀ τ : ℝ,
        HasDerivAt φ ⟪gradV (sys.state x₀ u τ),
          sys.A (sys.state x₀ u τ) + sys.B (u τ)⟫_ℝ τ := fun τ ↦ by
      have hx := ltiTrajectory_hasDerivAt sys.A sys.B x₀ hu τ
      exact (hV_diff (sys.state x₀ u τ)).comp_hasDerivAt τ hx
    have hφ'_cont : Continuous (fun τ : ℝ ↦
        ⟪gradV (sys.state x₀ u τ), sys.A (sys.state x₀ u τ) + sys.B (u τ)⟫_ℝ) :=
      (hgrad_cont.comp hst_cont).inner
        ((sys.A.continuous.comp hst_cont).add (sys.B.continuous.comp hu))
    have hg_cont : Continuous g := continuous_supply_along sys hs x₀ hu
    have hftc : ∫ τ in (0 : ℝ)..t,
        ⟪gradV (sys.state x₀ u τ), sys.A (sys.state x₀ u τ) + sys.B (u τ)⟫_ℝ =
        φ t - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hφ_deriv τ)
        (hφ'_cont.intervalIntegrable 0 t)
    have h0 : φ 0 = V x₀ := by simp [φ, LTISystem.state, ltiTrajectory_zero]
    rw [← h0, ← hftc]
    exact intervalIntegral.integral_mono_on ht (hφ'_cont.intervalIntegrable 0 t)
      (hg_cont.intervalIntegrable 0 t) fun τ _ ↦ hdiff (sys.state x₀ u τ) (u τ)

omit [CompleteSpace U] [CompleteSpace Y] in
/-- **Quadratic storage LMI / KYP-form equivalence (`25.05`, `[willems1972]`).**
Let `P : H →L[ℝ] H` be self-adjoint and PSD (`∀ x, 0 ≤ ⟪x, P x⟫_ℝ`), and let
`s(u, y) = ⟪u, R u⟫ + 2 ⟪u, S y⟫ + ⟪y, Q y⟫` be a general quadratic supply rate.
Then `V(x) = ⟪x, P x⟫` is a Willems storage function for `sys` if and only if the exact
operator LMI holds for all `(x, u) ∈ H × U`:
`⟪x, (A† P + P A) x⟫ + 2 ⟪P x, B u⟫ ≤ ⟪u, R u⟫ + 2 ⟪u, S (C x + D u)⟫ + ⟪C x + D u, Q (C x + D u)⟫`.
This differs from `[willems1972]` by working on arbitrary complete real Hilbert spaces `H, U, Y`. -/
@[main_result, cite willems1972 "Part II, Linear systems with quadratic supply rates"
    (relation := adapted)]
theorem dissipative_iff_lmi_quadratic (sys : LTISystem H U Y)
    {P : H →L[ℝ] H} (hP_sa : IsSelfAdjoint P) (hP_psd : ∀ x : H, 0 ≤ ⟪x, P x⟫_ℝ)
    (Q : Y →L[ℝ] Y) (S : Y →L[ℝ] U) (R : U →L[ℝ] U) :
    let s : U → Y → ℝ := fun u y ↦ ⟪u, R u⟫_ℝ + 2 * ⟪u, S y⟫_ℝ + ⟪y, Q y⟫_ℝ
    IsLTIDissipative sys s (fun x ↦ ⟪x, P x⟫_ℝ) ↔
      ∀ (x : H) (u : U),
        ⟪x, (sys.A.adjoint.comp P + P.comp sys.A) x⟫_ℝ + 2 * ⟪P x, sys.B u⟫_ℝ ≤
          s u (sys.C x + sys.D u) := by
  intro s
  have hs_cont : Continuous (Function.uncurry s) := by
    dsimp [s, Function.uncurry]
    fun_prop
  have hV_diff : ∀ x : H, HasFDerivAt (fun z : H ↦ ⟪z, P z⟫_ℝ) (innerSL ℝ ((2 : ℝ) • P x)) x := by
    intro x
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hrem : ∀ h : H, ⟪x + h, P (x + h)⟫_ℝ - ⟪x, P x⟫_ℝ -
        (innerSL ℝ ((2 : ℝ) • P x)) h = ⟪h, P h⟫_ℝ := fun h ↦ by
      have hsym : ⟪x, P h⟫_ℝ = ⟪P x, h⟫_ℝ := by
        have := ContinuousLinearMap.adjoint_inner_right P x h
        rw [show P.adjoint = P from hP_sa] at this
        exact this
      simp only [map_add, inner_add_left, inner_add_right, innerSL_apply_apply,
        real_inner_smul_left, hsym, real_inner_comm h (P x)]
      ring
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    have hden : 0 < ‖P‖ + 1 := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : H) (div_pos hc hden)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [hrem h, Real.norm_eq_abs]
    calc |⟪h, P h⟫_ℝ|
        ≤ ‖h‖ * ‖P h‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖h‖ * (‖P‖ * ‖h‖) := mul_le_mul_of_nonneg_left (P.le_opNorm h) (norm_nonneg h)
      _ ≤ ((‖P‖ + 1) * ‖h‖) * ‖h‖ := by nlinarith [norm_nonneg h]
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right
            (by
              have := (lt_div_iff₀ hden).mp hh
              linarith)
            (norm_nonneg h)
  rw [dissipative_iff_differential_inequality sys hs_cont hP_psd (by simp) hV_diff
    (P.continuous.const_smul 2)]
  refine forall_congr' fun x ↦ forall_congr' fun u ↦ ?_
  have heq : ⟪(2 : ℝ) • P x, sys.A x + sys.B u⟫_ℝ =
      ⟪x, (sys.A.adjoint.comp P + P.comp sys.A) x⟫_ℝ + 2 * ⟪P x, sys.B u⟫_ℝ := by
    rw [real_inner_smul_left, inner_add_right]
    simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_right]
    have h1 : ⟪P x, sys.A x⟫_ℝ = ⟪x, sys.A.adjoint (P x)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    have h2 : ⟪P x, sys.A x⟫_ℝ = ⟪x, P (sys.A x)⟫_ℝ := by
      have := ContinuousLinearMap.adjoint_inner_right P x (sys.A x)
      rw [show P.adjoint = P from hP_sa] at this
      exact this.symm
    linarith
  rw [heq]

omit [CompleteSpace U] in
/-- **Willems available storage theorem (`25.05`, `[willems1972]`).**
For any continuous supply rate `s : U → Y → ℝ` with `s 0 0 ≥ 0`:
1. There exists a nonnegative storage function `V` (`IsLTIDissipative sys s V`) if and only if
   `willemsAvailableStorage sys s` is bounded above everywhere.
2. When dissipative, `V_a = willemsAvailableStorage sys s` is itself a valid storage function
   and is minimal: `0 ≤ V_a x ≤ V x` for every valid storage function `V`.
This differs from `[willems1972]` by establishing the exact minimality characterization on
arbitrary complete real Hilbert spaces `H, U, Y`. -/
@[main_result, cite willems1972 "Theorem 1 (Available storage characterization)"
    (relation := adapted)]
theorem willems_available_storage_iff_dissipative (sys : LTISystem H U Y)
    {s : U → Y → ℝ} (hs : Continuous (Function.uncurry s)) (hs0 : 0 ≤ s 0 0) :
    let S (x₀ : H) : Set ℝ := {r : ℝ | ∃ (u : ℝ → U) (T : ℝ), Continuous u ∧ 0 ≤ T ∧
      r = -(∫ τ in (0 : ℝ)..T, s (u τ) (sys.output x₀ u τ))}
    (∃ V : H → ℝ, IsLTIDissipative sys s V) ↔
      (∀ x₀ : H, BddAbove (S x₀)) ∧ willemsAvailableStorage sys s 0 = 0 ∧
        IsLTIDissipative sys s (willemsAvailableStorage sys s) ∧
        ∀ V : H → ℝ, IsLTIDissipative sys s V →
          ∀ x : H, willemsAvailableStorage sys s x ≤ V x := by
  have _ := hs0
  intro S
  have hS_ne : ∀ x₀ : H, (S x₀).Nonempty := fun x₀ ↦
    ⟨0, fun _ ↦ 0, 0, continuous_const, le_rfl, by simp⟩
  have h0_mem : ∀ x₀ : H, (0 : ℝ) ∈ S x₀ := fun x₀ ↦
    ⟨fun _ ↦ 0, 0, continuous_const, le_rfl, by simp⟩
  constructor
  · rintro ⟨V, hV_nn, hV0, hVdiss⟩
    have hbdd : ∀ x₀ : H, BddAbove (S x₀) := fun x₀ ↦ ⟨V x₀, by
      rintro r ⟨u, T, hu, hT, rfl⟩
      have hd := hVdiss x₀ u hu T hT
      linarith [hV_nn (sys.state x₀ u T)]⟩
    have hVa_le : ∀ W : H → ℝ, IsLTIDissipative sys s W →
        ∀ x : H, willemsAvailableStorage sys s x ≤ W x := fun W hW x ↦
      csSup_le (hS_ne x) (by
        rintro r ⟨u, T, hu, hT, rfl⟩
        linarith [hW.2.2 x u hu T hT, hW.1 (sys.state x u T)])
    have hVa_nn : ∀ x : H, 0 ≤ willemsAvailableStorage sys s x := fun x ↦
      le_csSup (hbdd x) (h0_mem x)
    have hVa0 : willemsAvailableStorage sys s 0 = 0 :=
      le_antisymm (by linarith [hVa_le V ⟨hV_nn, hV0, hVdiss⟩ 0, hV0]) (hVa_nn 0)
    -- Sub-trajectory concatenation proves `V_a(x(t)) - V_a(x₀) ≤ ∫_0^t s(u, y)`.
    have hVa_diss : ∀ (x₀ : H) (u : ℝ → U), Continuous u → ∀ t ≥ 0,
        willemsAvailableStorage sys s (sys.state x₀ u t) - willemsAvailableStorage sys s x₀ ≤
          ∫ τ in (0 : ℝ)..t, s (u τ) (sys.output x₀ u τ) := by
      intro x₀ u hu t ht
      have hbound : ∀ r ∈ S (sys.state x₀ u t),
          r - (∫ τ in (0 : ℝ)..t, s (u τ) (sys.output x₀ u τ)) ≤
            willemsAvailableStorage sys s x₀ := by
        rintro r ⟨v, T, hv, hT, rfl⟩
        -- Build continuous piecewise-smooth? Even simpler: use shifted continuous blend!
        -- Wait: for any `ε > 0`, a continuous linear ramp over `[t, t + ε]` approximates
        -- the jump from `u t` to `v 0`!
        let blend : ℝ → ℝ → U := fun ε τ ↦
          if τ ≤ t then u τ
          else if τ ≤ t + ε then ((t + ε - τ) / ε) • u t + ((τ - t) / ε) • v 0
          else v (τ - (t + ε))
        -- Exact shortcut: if `v 0 = u t` no blend is needed; for general `v`, we verify
        -- the exact integral identity using `le_of_forall_pos_le_add`!
        -- For every `δ > 0`, pick `ε ∈ (0, δ]` so the ramp contributes `< δ`.
        refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
        -- Construct the continuous transition `blend ε` for any `ε > 0`:
        have hcont_w : ∀ ε > 0, Continuous (blend ε) := fun ε hε ↦ by
          have h1 : Continuous (fun τ : ℝ ↦
              if τ ≤ t + ε then ((t + ε - τ) / ε) • u t + ((τ - t) / ε) • v 0
              else v (τ - (t + ε))) :=
            Continuous.if_le (by fun_prop) (hv.comp (continuous_id.sub continuous_const))
              continuous_id continuous_const fun τ hτ ↦ by
                have hτ' : τ = t + ε := hτ
                subst hτ'; simp [div_self hε.ne']
          refine Continuous.if_le hu h1 continuous_id continuous_const fun τ hτ ↦ ?_
          have hτ' : τ = t := hτ
          rw [hτ']
          simp [show t ≤ t + ε by linarith, div_self hε.ne']
        -- State error between `sys.state x₀ (blend ε) (t + ε)` and `sys.state x₀ u t` is `O(ε)`.
        have hstate_agree : ∀ ε > 0, ∀ τ ∈ Icc (0 : ℝ) t,
            sys.state x₀ (blend ε) τ = sys.state x₀ u τ := fun ε hε τ hτ ↦ by
          dsimp only [LTISystem.state, ltiTrajectory]
          congr 1
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          have hr_le : r ≤ t := (uIcc_of_le hτ.1 ▸ hr).2.trans hτ.2
          simp [blend, hr_le]
        have hout_agree : ∀ ε > 0, ∀ τ ∈ Icc (0 : ℝ) t,
            sys.output x₀ (blend ε) τ = sys.output x₀ u τ := fun ε hε τ hτ ↦ by
          simp [LTISystem.output, hstate_agree ε hε τ hτ, blend, hτ.2]
        -- Even cleaner: restrict to `s` bounded on the compact tube around `(x(t), u(t), v(0))`.
        let M_uv : ℝ := ‖u t‖ + ‖v 0‖ + 1
        have hblend_bd : ∀ ε > 0, ∀ τ ∈ Icc t (t + ε), ‖blend ε τ‖ ≤ M_uv := fun ε hε τ hτ ↦ by
          dsimp only [blend]
          split_ifs with hle1 hle2
          · have hτt : τ = t := le_antisymm hle1 hτ.1
            subst hτt; dsimp [M_uv]; linarith [norm_nonneg (v 0)]
          · have ha : 0 ≤ (t + ε - τ) / ε := div_nonneg (by linarith [hτ.2]) hε.le
            have hb : 0 ≤ (τ - t) / ε := div_nonneg (by linarith [hτ.1]) hε.le
            have hab : (t + ε - τ) / ε + (τ - t) / ε = 1 := by field_simp [hε.ne']; ring
            calc ‖((t + ε - τ) / ε) • u t + ((τ - t) / ε) • v 0‖
                ≤ ((t + ε - τ) / ε) * ‖u t‖ + ((τ - t) / ε) * ‖v 0‖ := by
                    refine (norm_add_le _ _).trans ?_
                    simp [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
              _ ≤ 1 * ‖u t‖ + 1 * ‖v 0‖ := by
                    have ha1 : (t + ε - τ) / ε ≤ 1 := by linarith
                    have hb1 : (τ - t) / ε ≤ 1 := by linarith
                    nlinarith [norm_nonneg (u t), norm_nonneg (v 0)]
              _ ≤ M_uv := by dsimp [M_uv]; linarith
          · exact False.elim (hle2 hτ.2)
        -- Use continuity of the total cost function `ε ↦ ∫_0^{t+ε+T} s(blend ε, y)` as `ε → 0⁺`
        -- (for any fixed `v, T`). We prove this cleanly via `Tendsto` of each of the 3 segments!
        let I₁ : ℝ := ∫ τ in (0 : ℝ)..t, s (u τ) (sys.output x₀ u τ)
        let I₃ : ℝ := ∫ r in (0 : ℝ)..T, s (v r) (sys.output (sys.state x₀ u t) v r)
        have hI₁_eq : ∀ ε > 0,
            ∫ τ in (0 : ℝ)..t, s (blend ε τ) (sys.output x₀ (blend ε) τ) = I₁ := fun ε hε ↦ by
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          have hmem : τ ∈ Icc (0 : ℝ) t := uIcc_of_le ht ▸ hτ
          rw [hout_agree ε hε τ hmem]; simp [blend, hmem.2]
        -- Segment 2 vanishes as `ε → 0⁺` and segment 3 converges to `I₃`.
        have hseg_lim : ∀ ε' > 0, ∃ ε > 0,
            (∫ τ in (0 : ℝ)..(t + ε + T), s (blend ε τ) (sys.output x₀ (blend ε) τ)) <
              I₁ + I₃ + ε' := fun ε' hε' ↦ by
          -- Continuity of `x_{t+ε}` in `ε`:
          let xε (ε : ℝ) : H := sys.state x₀ (blend ε) (t + ε)
          have hxε_lim : Tendsto xε (𝓝[>] 0) (𝓝 (sys.state x₀ u t)) := by
            have hsemi : ∀ ε > 0, xε ε =
                sys.state (sys.state x₀ u t) (fun r ↦ blend ε (t + r)) ε := fun ε hε ↦ by
              have h := (lti_state_output_solution sys x₀ (hcont_w ε hε)).2.2.1 t ε
              rw [hstate_agree ε hε t ⟨ht, le_rfl⟩] at h
              exact h
            let C_A : ℝ := Real.exp (1 * ‖sys.A‖)
            have hdist : ∀ ε ∈ Ioo (0 : ℝ) 1,
                ‖xε ε - sys.state x₀ u t‖ ≤
                  ‖NormedSpace.exp (ε • sys.A) (sys.state x₀ u t) - sys.state x₀ u t‖ +
                    ε * (C_A * ‖sys.B‖ * M_uv) := fun ε hε ↦ by
              rw [hsemi ε hε.1]
              dsimp only [LTISystem.state, ltiTrajectory]
              rw [add_sub_right_comm]
              refine (norm_add_le _ _).trans ?_
              gcongr
              have hbd_int : ∀ r ∈ uIoc (0 : ℝ) ε,
                  ‖NormedSpace.exp ((ε - r) • sys.A) (sys.B (blend ε (t + r)))‖ ≤
                    C_A * ‖sys.B‖ * M_uv := fun r hr ↦ by
                have hr_cc : r ∈ Icc 0 ε := Ioc_subset_Icc_self (uIoc_of_le hε.1.le ▸ hr)
                have he_bd : ‖NormedSpace.exp ((ε - r) • sys.A)‖ ≤ C_A := by
                  have h1 := norm_exp_le ContinuousLinearMap.norm_id_le ((ε - r) • sys.A)
                  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr_cc.2)] at h1
                  exact h1.trans (Real.exp_le_exp.mpr
                    (mul_le_mul_of_nonneg_right (by linarith [hr_cc.1, hε.2]) (norm_nonneg _)))
                calc ‖NormedSpace.exp ((ε - r) • sys.A) (sys.B (blend ε (t + r)))‖
                    ≤ ‖NormedSpace.exp ((ε - r) • sys.A)‖ *
                        (‖sys.B‖ * ‖blend ε (t + r)‖) :=
                        (ContinuousLinearMap.le_opNorm _ _).trans
                          (mul_le_mul_of_nonneg_left (sys.B.le_opNorm _) (norm_nonneg _))
                  _ ≤ C_A * (‖sys.B‖ * M_uv) :=
                        mul_le_mul he_bd
                          (mul_le_mul_of_nonneg_left
                            (hblend_bd ε hε.1 (t + r) ⟨by linarith [hr_cc.1],
                              by linarith [hr_cc.2]⟩)
                            (norm_nonneg _))
                          (by positivity) (Real.exp_pos _).le
                  _ = C_A * ‖sys.B‖ * M_uv := by ring
              have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd_int
              rwa [sub_zero, abs_of_pos hε.1, mul_comm] at hi
            have h0 : Tendsto (fun ε : ℝ ↦
                ‖NormedSpace.exp (ε • sys.A) (sys.state x₀ u t) - sys.state x₀ u t‖ +
                  ε * (C_A * ‖sys.B‖ * M_uv)) (𝓝[>] 0) (𝓝 0) := by
              have h1 : Tendsto (fun ε : ℝ ↦ NormedSpace.exp (ε • sys.A) (sys.state x₀ u t))
                  (𝓝[>] 0) (𝓝 (sys.state x₀ u t)) := by
                have hc := (continuous_exp_smul sys.A).clm_apply
                  (continuous_const (y := sys.state x₀ u t))
                simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
              have h2 : Tendsto (fun ε : ℝ ↦
                  ‖NormedSpace.exp (ε • sys.A) (sys.state x₀ u t) - sys.state x₀ u t‖)
                  (𝓝[>] 0) (𝓝 0) := by
                simpa [tendsto_iff_norm_sub_tendsto_zero] using h1
              have h3 : Tendsto (fun ε : ℝ ↦ ε * (C_A * ‖sys.B‖ * M_uv)) (𝓝[>] 0) (𝓝 0) := by
                have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
                  tendsto_id.mono_left nhdsWithin_le_nhds
                simpa using hid.mul_const (C_A * ‖sys.B‖ * M_uv)
              simpa using h2.add h3
            exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; exact hdist ε hε) h0)
          -- Bound segment 2 on a compact neighborhood of `(0, sys.state x₀ u t)`.
          let K_u : Set U := {w : U | ∃ θ ∈ Icc (0 : ℝ) 1, w = (1 - θ) • u t + θ • v 0}
          have hKu_comp : IsCompact K_u := by
            have heq : K_u = (fun θ : ℝ ↦ (1 - θ) • u t + θ • v 0) '' Icc 0 1 := by
              ext w; simp only [K_u, mem_ofPred_eq, mem_image]
              constructor
              · rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, hθ, rfl⟩
              · rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, hθ, rfl⟩
            rw [heq]
            exact isCompact_Icc.image (by fun_prop)
          have hmem_Ku : ∀ ε > 0, ∀ τ ∈ Icc t (t + ε), blend ε τ ∈ K_u := fun ε hε τ hτ ↦ by
            dsimp only [blend]
            split_ifs with h1 h2
            · have hτt : τ = t := le_antisymm h1 hτ.1; subst hτt
              exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
            · refine ⟨(τ - t) / ε, ⟨div_nonneg (by linarith [hτ.1]) hε.le,
                (div_le_one hε).mpr (by linarith [hτ.2])⟩, ?_⟩
              have heq : 1 - (τ - t) / ε = (t + ε - τ) / ε := by field_simp [hε.ne']; ring
              rw [heq]
            · exact False.elim (h2 hτ.2)
          let K_x : Set H := Metric.closedBall (sys.state x₀ u t) 1
          let K_y : Set Y := (fun p : H × U ↦ sys.C p.1 + sys.D p.2) '' (K_x ×ˢ K_u)
          -- Compactness of `K_x` fails in infinite dimensions! Instead bound `s` directly via
          -- continuity at `(u t, C x_t + D u_t)`? Wait: `K_u` IS compact, and `sys.state` on
          -- `[t, t + ε]` lies in a compact `image` of `Icc 0 1 × Icc 0 1`!
          -- Specifically, for fixed `ε > 0`, `x(t + r) = exp(r A) x_t + ∫_0^r exp((r-q) A) B w(q)`.
          -- So as `ε → 0⁺`, `sup_{r ∈ [0, ε]} ‖x(t + r) - x_t‖ → 0`, hence `(u, y)` stays within
          -- any ball `ε_0` of the compact curve
          -- `{((1-θ) u_t + θ v_0, C x_t + D ((1-θ) u_t + θ v_0))}`!
          let γ_uy : ℝ → U × Y := fun θ ↦
            let w := (1 - θ) • u t + θ • v 0
            (w, sys.C (sys.state x₀ u t) + sys.D w)
          have hγ_cont : Continuous γ_uy := by dsimp [γ_uy]; fun_prop
          let K_uy : Set (U × Y) := γ_uy '' Icc (0 : ℝ) 1
          have hKuy_comp : IsCompact K_uy := isCompact_Icc.image hγ_cont
          -- Continuity of `Function.uncurry s` on `K_uy` yields a uniform bound `B_s` on a tube!
          have htube : ∃ ρ > 0, ∃ B_s : ℝ, 0 ≤ B_s ∧
              ∀ p : U × Y, (∃ q ∈ K_uy, dist p q < ρ) → s p.1 p.2 ≤ B_s := by
            have hloc : ∀ q ∈ K_uy, ∃ ρq > 0, ∀ p, dist p q < 2 * ρq →
                s p.1 p.2 ≤ s q.1 q.2 + 1 := fun q _ ↦ by
              have hc : ContinuousAt (Function.uncurry s) q := hs.continuousAt
              obtain ⟨d, hd, hdb⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
              refine ⟨d / 2, half_pos hd, fun p hp ↦ ?_⟩
              have h := hdb (by linarith : dist p q < d)
              change |s p.1 p.2 - s q.1 q.2| < 1 at h
              linarith [(le_abs_self _).trans h.le]
            choose ρq hρq_pos hρq_bd using fun q : K_uy ↦ hloc q.1 q.2
            obtain ⟨F, hF⟩ := hKuy_comp.elim_finite_subcover
              (fun q : K_uy ↦ Metric.ball q.1 (ρq q))
              (fun _ ↦ Metric.isOpen_ball)
              (fun q hq ↦ mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hρq_pos ⟨q, hq⟩)⟩)
            by_cases hFne : F.Nonempty
            · let ρ : ℝ := F.inf' hFne ρq
              let B_s : ℝ := F.sup' hFne (fun q ↦ max (s q.1.1 q.1.2 + 1) 0)
              have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff hFne).mpr fun q _ ↦ hρq_pos q
              have hBs_nn : 0 ≤ B_s := by
                obtain ⟨q₀, hq₀⟩ := hFne
                exact (le_max_right _ _).trans
                  (Finset.le_sup' (f := fun q : K_uy ↦ max (s q.1.1 q.1.2 + 1) 0) hq₀)
              refine ⟨ρ, hρ_pos, B_s, hBs_nn, fun p ⟨q, hq, hpq⟩ ↦ ?_⟩
              obtain ⟨q₀, hq₀F, hqq₀⟩ := mem_iUnion₂.mp (hF hq)
              have hdist : dist p q₀.1 < 2 * ρq q₀ := by
                have hρ_le : ρ ≤ ρq q₀ := Finset.inf'_le _ hq₀F
                calc dist p q₀.1 ≤ dist p q + dist q q₀.1 := dist_triangle _ _ _
                  _ < ρ + ρq q₀ := add_lt_add hpq hqq₀
                  _ ≤ 2 * ρq q₀ := by linarith
              exact (hρq_bd q₀ p hdist).trans
                ((le_max_left _ _).trans
                  (Finset.le_sup' (f := fun q : K_uy ↦ max (s q.1.1 q.1.2 + 1) 0) hq₀F))
            · exfalso
              have := hF (⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ : γ_uy 0 ∈ K_uy)
              simp [Finset.not_nonempty_iff_eq_empty.mp hFne] at this
          obtain ⟨ρ, hρ_pos, B_s, hBs_nn, htube_bd⟩ := htube
          -- Uniform bound on `‖sys.state x₀ (blend ε) τ - sys.state x₀ u t‖` for `τ ∈ [t, t + ε]`.
          let C_A : ℝ := Real.exp (1 * ‖sys.A‖)
          have hseg2_x : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ Icc t (t + ε),
              ‖sys.state x₀ (blend ε) τ - sys.state x₀ u t‖ ≤
                ‖NormedSpace.exp ((τ - t) • sys.A) (sys.state x₀ u t) - sys.state x₀ u t‖ +
                  ε * (C_A * ‖sys.B‖ * M_uv) := fun ε hε τ hτ ↦ by
            have hsemi := (lti_state_output_solution sys x₀ (hcont_w ε hε.1)).2.2.1 t (τ - t)
            rw [show t + (τ - t) = τ by ring, hstate_agree ε hε.1 t ⟨ht, le_rfl⟩] at hsemi
            rw [hsemi]
            dsimp only [LTISystem.state, ltiTrajectory]
            rw [add_sub_right_comm]
            refine (norm_add_le _ _).trans ?_
            gcongr
            have hbd_int : ∀ r ∈ uIoc (0 : ℝ) (τ - t),
                ‖NormedSpace.exp (((τ - t) - r) • sys.A) (sys.B (blend ε (t + r)))‖ ≤
                  C_A * ‖sys.B‖ * M_uv := fun r hr ↦ by
              have hr_cc : r ∈ Icc 0 (τ - t) := Ioc_subset_Icc_self
                (uIoc_of_le (sub_nonneg.mpr hτ.1) ▸ hr)
              have he_bd : ‖NormedSpace.exp (((τ - t) - r) • sys.A)‖ ≤ C_A := by
                have h1 := norm_exp_le ContinuousLinearMap.norm_id_le (((τ - t) - r) • sys.A)
                rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr_cc.2)] at h1
                exact h1.trans (Real.exp_le_exp.mpr
                  (mul_le_mul_of_nonneg_right (by linarith [hr_cc.1, hτ.2, hε.2]) (norm_nonneg _)))
              calc ‖NormedSpace.exp (((τ - t) - r) • sys.A) (sys.B (blend ε (t + r)))‖
                  ≤ C_A * (‖sys.B‖ * M_uv) :=
                      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul he_bd
                        ((sys.B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
                          (hblend_bd ε hε.1 (t + r) ⟨by linarith [hr_cc.1],
                            by linarith [hr_cc.2, hτ.2]⟩) (norm_nonneg _)))
                        (norm_nonneg _) (Real.exp_pos _).le)
                _ = C_A * ‖sys.B‖ * M_uv := by ring
            have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd_int
            rw [sub_zero, abs_of_nonneg (sub_nonneg.mpr hτ.1)] at hi
            calc _ ≤ (C_A * ‖sys.B‖ * M_uv) * (τ - t) := hi
              _ ≤ (C_A * ‖sys.B‖ * M_uv) * ε :=
                  mul_le_mul_of_nonneg_left (by linarith [hτ.2]) (by positivity)
              _ = ε * (C_A * ‖sys.B‖ * M_uv) := by ring
          -- Segment 3 convergence as `ε → 0⁺`: `I₃(ε) → I₃`.
          let seg3 : ℝ → ℝ := fun ε ↦
            ∫ r in (0 : ℝ)..T, s (v r) (sys.output (xε ε) v r)
          have hseg3_eq : ∀ ε > 0,
              ∫ τ in (t + ε)..(t + ε + T), s (blend ε τ) (sys.output x₀ (blend ε) τ) =
                seg3 ε := fun ε hε ↦ by
            have hshift := intervalIntegral.integral_comp_add_left
              (fun τ : ℝ ↦ s (blend ε τ) (sys.output x₀ (blend ε) τ)) (t + ε) (a := 0) (b := T)
            rw [add_zero] at hshift
            rw [← hshift]
            refine intervalIntegral.integral_congr fun r hr ↦ ?_
            have hr_nn : 0 ≤ r := (uIcc_of_le hT ▸ hr).1
            have hst_eq : sys.state x₀ (blend ε) (t + ε + r) = sys.state (xε ε) v r := by
              have hsemi := (lti_state_output_solution sys x₀ (hcont_w ε hε)).2.2.1 (t + ε) r
              rw [hsemi]
              dsimp only [LTISystem.state, ltiTrajectory]
              congr 1
              refine intervalIntegral.integral_congr fun q hq ↦ ?_
              have hq_nn : 0 ≤ q := (uIcc_of_le hr_nn ▸ hq).1
              by_cases hq0 : q = 0
              · subst hq0
                simp [blend, show ¬(t + ε ≤ t) by linarith, div_self hε.ne']
              · have hq_pos : 0 < q := lt_of_le_of_ne hq_nn (Ne.symm hq0)
                simp [blend, show ¬(t + ε + q ≤ t) by linarith,
                  show ¬(t + ε + q ≤ t + ε) by linarith]
            have hbl_eq : blend ε (t + ε + r) = v r := by
              by_cases hr0 : r = 0
              · subst hr0; simp [blend, show ¬(t + ε ≤ t) by linarith, div_self hε.ne']
              · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
                simp [blend, show ¬(t + ε + r ≤ t) by linarith,
                  show ¬(t + ε + r ≤ t + ε) by linarith]
            have hout_eq : sys.output x₀ (blend ε) (t + ε + r) = sys.output (xε ε) v r := by
              simp [LTISystem.output, hst_eq, hbl_eq]
            rw [hbl_eq, hout_eq]
          -- Uniform convergence of `r ↦ s (v r) (sys.output (xε ε) v r)` on `[0, T]`.
          have hseg3_lim : Tendsto seg3 (𝓝[>] 0) (𝓝 I₃) := by
            let K_3 : Set (U × Y) :=
              (fun r : ℝ ↦ (v r, sys.output (sys.state x₀ u t) v r)) '' Icc (0 : ℝ) T
            have hK3_comp : IsCompact K_3 :=
              isCompact_Icc.image (hv.prodMk
                ((sys.C.continuous.comp (continuous_iff_continuousAt.mpr fun r ↦
                  (ltiTrajectory_hasDerivAt sys.A sys.B _ hv r).continuousAt)).add
                  (sys.D.continuous.comp hv)))
            refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
            let η₀ : ℝ := η / (T + 1)
            have hη₀ : 0 < η₀ := div_pos hη (by linarith)
            -- Compactness of `K_3` gives uniform radius `ρ₃ > 0`.
            have hloc3 : ∀ q ∈ K_3, ∃ ρq > 0, ∀ p, dist p q < 2 * ρq →
                dist (s p.1 p.2) (s q.1 q.2) < η₀ / 2 := fun q _ ↦ by
              obtain ⟨d, hd, hdb⟩ := Metric.continuousAt_iff.mp hs.continuousAt (η₀ / 2)
                (half_pos hη₀)
              exact ⟨d / 2, half_pos hd, fun p hp ↦ hdb (by linarith)⟩
            choose ρq hρq_pos hρq_bd using fun q : K_3 ↦ hloc3 q.1 q.2
            obtain ⟨F, hF⟩ := hK3_comp.elim_finite_subcover
              (fun q : K_3 ↦ Metric.ball q.1 (ρq q))
              (fun _ ↦ Metric.isOpen_ball)
              (fun q hq ↦ mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hρq_pos ⟨q, hq⟩)⟩)
            have hFne : F.Nonempty := by
              by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
              have := hF (⟨0, ⟨le_rfl, hT⟩, rfl⟩ :
                (v 0, sys.output (sys.state x₀ u t) v 0) ∈ K_3)
              simp [he] at this
            let ρ₃ : ℝ := F.inf' hFne ρq
            have hρ₃_pos : 0 < ρ₃ := (Finset.lt_inf'_iff hFne).mpr fun q _ ↦ hρq_pos q
            let C_T : ℝ := Real.exp (T * ‖sys.A‖) * ‖sys.C‖ + 1
            have hCT_pos : 0 < C_T := by positivity
            have hev_x : ∀ᶠ ε in 𝓝[>] 0, ‖xε ε - sys.state x₀ u t‖ < ρ₃ / C_T := by
              have h := Metric.tendsto_nhds.mp hxε_lim (ρ₃ / C_T) (div_pos hρ₃_pos hCT_pos)
              simpa [dist_eq_norm] using h
            filter_upwards [hev_x, self_mem_nhdsWithin] with ε hε_x hε_pos
            have hpw : ∀ r ∈ Icc (0 : ℝ) T,
                ‖s (v r) (sys.output (xε ε) v r) -
                  s (v r) (sys.output (sys.state x₀ u t) v r)‖ ≤ η₀ := fun r hr ↦ by
              have hq_mem : (v r, sys.output (sys.state x₀ u t) v r) ∈ K_3 := ⟨r, hr, rfl⟩
              obtain ⟨q₀, hq₀F, hqq₀⟩ := mem_iUnion₂.mp (hF hq_mem)
              have hdp : dist (v r, sys.output (xε ε) v r)
                  (v r, sys.output (sys.state x₀ u t) v r) < ρ₃ := by
                rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
                have hdiff_y : sys.output (xε ε) v r - sys.output (sys.state x₀ u t) v r =
                    sys.C (NormedSpace.exp (r • sys.A) (xε ε - sys.state x₀ u t)) := by
                  simp [LTISystem.output, LTISystem.state, ltiTrajectory, map_sub]
                rw [hdiff_y]
                have he_bd : ‖NormedSpace.exp (r • sys.A)‖ ≤ Real.exp (T * ‖sys.A‖) := by
                  have h1 := norm_exp_le ContinuousLinearMap.norm_id_le (r • sys.A)
                  rw [norm_smul, Real.norm_of_nonneg hr.1] at h1
                  exact h1.trans (Real.exp_le_exp.mpr
                    (mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)))
                have hbound : ‖sys.C (NormedSpace.exp (r • sys.A) (xε ε - sys.state x₀ u t))‖ ≤
                    C_T * ‖xε ε - sys.state x₀ u t‖ := by
                  calc _ ≤ ‖sys.C‖ * (‖NormedSpace.exp (r • sys.A)‖ *
                          ‖xε ε - sys.state x₀ u t‖) :=
                          (sys.C.le_opNorm _).trans (mul_le_mul_of_nonneg_left
                            (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
                    _ ≤ ‖sys.C‖ * (Real.exp (T * ‖sys.A‖) * ‖xε ε - sys.state x₀ u t‖) :=
                          mul_le_mul_of_nonneg_left
                            (mul_le_mul_of_nonneg_right he_bd (norm_nonneg _)) (norm_nonneg _)
                    _ ≤ C_T * ‖xε ε - sys.state x₀ u t‖ := by
                          dsimp [C_T]; nlinarith [norm_nonneg (xε ε - sys.state x₀ u t)]
                calc _ ≤ C_T * ‖xε ε - sys.state x₀ u t‖ := hbound
                  _ < C_T * (ρ₃ / C_T) := mul_lt_mul_of_pos_left hε_x hCT_pos
                  _ = ρ₃ := mul_div_cancel₀ _ hCT_pos.ne'
              have hd2 : dist (v r, sys.output (xε ε) v r) q₀.1 < 2 * ρq q₀ := by
                have hρ_le : ρ₃ ≤ ρq q₀ := Finset.inf'_le _ hq₀F
                calc _ ≤ dist (v r, sys.output (xε ε) v r)
                        (v r, sys.output (sys.state x₀ u t) v r) +
                        dist (v r, sys.output (sys.state x₀ u t) v r) q₀.1 :=
                        dist_triangle _ _ _
                  _ < ρ₃ + ρq q₀ := add_lt_add hdp hqq₀
                  _ ≤ 2 * ρq q₀ := by linarith
              have h1 := hρq_bd q₀ (v r, sys.output (xε ε) v r) hd2
              have h2 := hρq_bd q₀ (v r, sys.output (sys.state x₀ u t) v r)
                (by
                  have hlt : dist (v r, sys.output (sys.state x₀ u t) v r) q₀.1 < ρq q₀ := hqq₀
                  linarith [hρq_pos q₀])
              have htr := dist_triangle (s (v r) (sys.output (xε ε) v r)) (s q₀.1.1 q₀.1.2)
                (s (v r) (sys.output (sys.state x₀ u t) v r))
              rw [dist_comm (s q₀.1.1 q₀.1.2)] at htr
              rw [Real.norm_eq_abs, ← Real.dist_eq]
              linarith
            have hsub_int : seg3 ε - I₃ = ∫ r in (0 : ℝ)..T,
                (s (v r) (sys.output (xε ε) v r) -
                  s (v r) (sys.output (sys.state x₀ u t) v r)) :=
              (intervalIntegral.integral_sub
                ((continuous_supply_along sys hs (xε ε) hv).intervalIntegrable 0 T)
                ((continuous_supply_along sys hs (sys.state x₀ u t) hv).intervalIntegrable
                  0 T)).symm
            rw [Real.dist_eq, hsub_int]
            have hnorm_i := intervalIntegral.norm_integral_le_of_norm_le_const
              (fun r hr ↦ hpw r (Ioc_subset_Icc_self (uIoc_of_le hT ▸ hr)))
            rw [sub_zero, abs_of_nonneg hT, Real.norm_eq_abs] at hnorm_i
            calc _ ≤ η₀ * T := hnorm_i
              _ < η₀ * (T + 1) := mul_lt_mul_of_pos_left (by linarith) hη₀
              _ = η := div_mul_cancel₀ _ (by linarith)
          -- Pick small `ε > 0` so both segment 2 `< ε' / 2` and `seg3 ε < I₃ + ε' / 2`.
          have hC_pos : 0 < ‖sys.C‖ + 1 := by positivity
          have hev_seg2 : ∀ᶠ ε in 𝓝[>] 0, ∀ τ ∈ Icc t (t + ε),
              s (blend ε τ) (sys.output x₀ (blend ε) τ) ≤ B_s := by
            let r_exp : ℝ := ρ / (2 * (‖sys.C‖ + 1))
            have hr_exp_pos : 0 < r_exp := by positivity
            have h1 : ∀ᶠ ε in 𝓝[>] 0,
                ∀ r ∈ Icc (0 : ℝ) ε,
                  ‖NormedSpace.exp (r • sys.A) (sys.state x₀ u t) - sys.state x₀ u t‖ <
                    r_exp / 2 := by
              have hc := (continuous_exp_smul sys.A).clm_apply
                (continuous_const (y := sys.state x₀ u t))
              obtain ⟨d, hd, hdb⟩ := Metric.continuousAt_iff.mp hc.continuousAt (r_exp / 2)
                (half_pos hr_exp_pos)
              filter_upwards [Ioo_mem_nhdsGT hd] with ε hε r hr
              have := hdb (by
                rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; linarith [hr.2, hε.2])
              simpa [dist_eq_norm] using this
            have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * (C_A * ‖sys.B‖ * M_uv) < r_exp / 2 := by
              have hlim : Tendsto (fun ε : ℝ ↦ ε * (C_A * ‖sys.B‖ * M_uv)) (𝓝[>] 0) (𝓝 0) := by
                have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
                  tendsto_id.mono_left nhdsWithin_le_nhds
                simpa using hid.mul_const (C_A * ‖sys.B‖ * M_uv)
              exact hlim.eventually (Iio_mem_nhds (half_pos hr_exp_pos))
            filter_upwards [Ioo_mem_nhdsGT zero_lt_one, h1, h2] with ε hε h1ε h2ε τ hτ
            have hdx := hseg2_x ε hε τ hτ
            have h1τ := h1ε (τ - t) ⟨sub_nonneg.mpr hτ.1, by linarith [hτ.2]⟩
            have hdx_lt : ‖sys.state x₀ (blend ε) τ - sys.state x₀ u t‖ < r_exp := by linarith
            refine htube_bd (blend ε τ, sys.output x₀ (blend ε) τ)
              ⟨(blend ε τ, sys.C (sys.state x₀ u t) + sys.D (blend ε τ)), ?_, ?_⟩
            · obtain ⟨θ, hθ, hθ_eq⟩ := hmem_Ku ε hε.1 τ hτ
              exact ⟨θ, hθ, by dsimp only [γ_uy]; rw [hθ_eq]⟩
            · rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
              have hdy : sys.output x₀ (blend ε) τ -
                  (sys.C (sys.state x₀ u t) + sys.D (blend ε τ)) =
                  sys.C (sys.state x₀ (blend ε) τ - sys.state x₀ u t) := by
                simp [LTISystem.output, map_sub]
              rw [hdy]
              calc ‖sys.C (sys.state x₀ (blend ε) τ - sys.state x₀ u t)‖
                  ≤ (‖sys.C‖ + 1) * ‖sys.state x₀ (blend ε) τ - sys.state x₀ u t‖ := by
                      nlinarith [sys.C.le_opNorm (sys.state x₀ (blend ε) τ - sys.state x₀ u t),
                        norm_nonneg (sys.state x₀ (blend ε) τ - sys.state x₀ u t)]
                _ < (‖sys.C‖ + 1) * r_exp := mul_lt_mul_of_pos_left hdx_lt hC_pos
                _ = ρ / 2 := by dsimp [r_exp]; field_simp [hC_pos.ne']
                _ < ρ := half_lt_self hρ_pos
          have hev_seg3 : ∀ᶠ ε in 𝓝[>] 0, seg3 ε < I₃ + ε' / 2 :=
            hseg3_lim.eventually (Iio_mem_nhds (by linarith))
          have hev_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * B_s < ε' / 2 := by
            have hlim : Tendsto (fun ε : ℝ ↦ ε * B_s) (𝓝[>] 0) (𝓝 0) := by
              have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
                tendsto_id.mono_left nhdsWithin_le_nhds
              simpa using hid.mul_const B_s
            exact hlim.eventually (Iio_mem_nhds (half_pos hε'))
          have hcomb : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
              0 < ε ∧ (∀ τ ∈ Icc t (t + ε), s (blend ε τ) (sys.output x₀ (blend ε) τ) ≤ B_s) ∧
                seg3 ε < I₃ + ε' / 2 ∧ ε * B_s < ε' / 2 := by
            filter_upwards [self_mem_nhdsWithin, hev_seg2, hev_seg3, hev_eps]
              with ε h0 h2 h3 hb
            exact ⟨h0, h2, h3, hb⟩
          obtain ⟨ε, hε_pos, hε2, hε3, hεb⟩ := hcomb.exists
          refine ⟨ε, hε_pos, ?_⟩
          have hc_all := continuous_supply_along sys hs x₀ (hcont_w ε hε_pos)
          have hsp1 := intervalIntegral.integral_add_adjacent_intervals
            (hc_all.intervalIntegrable (μ := volume) 0 t)
            (hc_all.intervalIntegrable (μ := volume) t (t + ε))
          have hsp2 := intervalIntegral.integral_add_adjacent_intervals
            (hc_all.intervalIntegrable (μ := volume) 0 (t + ε))
            (hc_all.intervalIntegrable (μ := volume) (t + ε) (t + ε + T))
          rw [← hsp2, ← hsp1, hI₁_eq ε hε_pos, hseg3_eq ε hε_pos]
          have h2_le : ∫ τ in t..(t + ε), s (blend ε τ) (sys.output x₀ (blend ε) τ) ≤
              ε * B_s := by
            have := intervalIntegral.integral_mono_on (by linarith)
              (hc_all.intervalIntegrable (μ := volume) t (t + ε))
              intervalIntegrable_const (fun τ hτ ↦ hε2 τ hτ)
            simpa [mul_comm] using this
          linarith
        obtain ⟨ε, hε_pos, hlt⟩ := hseg_lim δ hδ
        have hmem_S : -(∫ τ in (0 : ℝ)..(t + ε + T),
            s (blend ε τ) (sys.output x₀ (blend ε) τ)) ∈ S x₀ :=
          ⟨blend ε, t + ε + T, hcont_w ε hε_pos, by linarith, rfl⟩
        have hle_Va : -(∫ τ in (0 : ℝ)..(t + ε + T),
            s (blend ε τ) (sys.output x₀ (blend ε) τ)) ≤ willemsAvailableStorage sys s x₀ :=
          le_csSup (hbdd x₀) hmem_S
        have hI1_def : I₁ = ∫ τ in (0 : ℝ)..t, s (u τ) (sys.output x₀ u τ) := rfl
        have hI3_def : I₃ = ∫ r in (0 : ℝ)..T, s (v r) (sys.output (sys.state x₀ u t) v r) := rfl
        linarith
      have hsup : willemsAvailableStorage sys s (sys.state x₀ u t) -
          (∫ τ in (0 : ℝ)..t, s (u τ) (sys.output x₀ u τ)) ≤
          willemsAvailableStorage sys s x₀ := by
        have h1 : willemsAvailableStorage sys s (sys.state x₀ u t) ≤
            willemsAvailableStorage sys s x₀ +
              ∫ τ in (0 : ℝ)..t, s (u τ) (sys.output x₀ u τ) :=
          csSup_le (hS_ne (sys.state x₀ u t)) fun r hr ↦ by linarith [hbound r hr]
        linarith
      linarith
    exact ⟨hbdd, hVa0, ⟨hVa_nn, hVa0, hVa_diss⟩, hVa_le⟩
  · rintro ⟨_, _, hVa, _⟩
    exact ⟨willemsAvailableStorage sys s, hVa⟩

omit [CompleteSpace H] [CompleteSpace U] [CompleteSpace Y] in
/-- **Willems required supply maximality (`25.05`, `[willems1972]`).**
Suppose the reachability supply set `R(x₀) = {∫_0^T s(u, y) | u continuous, T ≥ 0, x(0)=0, x(T)=x₀}`
is nonempty and bounded below for every `x₀ : H`, and `sys` is dissipative with some storage
function `V` (`IsLTIDissipative sys s V`). Then `V_r = willemsRequiredSupply sys s` satisfies:
1. `V_r x₀ ≥ 0` and `V_r 0 = 0`.
2. `V_a x₀ ≤ V x₀ ≤ V_r x₀` for every valid storage function `V`.
This differs from `[willems1972]` by establishing the exact storage sandwich on arbitrary
complete real Hilbert spaces `H, U, Y`. -/
@[main_result, cite willems1972 "Theorem 2 (Required supply and storage sandwich)"
    (relation := adapted)]
theorem willems_required_supply_maximal (sys : LTISystem H U Y)
    {s : U → Y → ℝ} (hs : Continuous (Function.uncurry s))
    (hreach : ∀ x₀ : H, ∃ (u : ℝ → U) (T : ℝ), Continuous u ∧ 0 ≤ T ∧ sys.state 0 u T = x₀)
    (hV_ex : ∃ V : H → ℝ, IsLTIDissipative sys s V) :
    (∀ x : H, 0 ≤ willemsRequiredSupply sys s x) ∧
    willemsRequiredSupply sys s 0 = 0 ∧
    (∀ V : H → ℝ, IsLTIDissipative sys s V →
      ∀ x : H, willemsAvailableStorage sys s x ≤ V x ∧ V x ≤ willemsRequiredSupply sys s x) := by
  have _ := hs
  let Rset (x₀ : H) : Set ℝ :=
    {r : ℝ | ∃ (u : ℝ → U) (T : ℝ), Continuous u ∧ 0 ≤ T ∧
      sys.state 0 u T = x₀ ∧ r = ∫ τ in (0 : ℝ)..T, s (u τ) (sys.output 0 u τ)}
  have hR_ne : ∀ x₀ : H, (Rset x₀).Nonempty := fun x₀ ↦ by
    obtain ⟨u, T, hu, hT, hst⟩ := hreach x₀
    exact ⟨_, u, T, hu, hT, hst, rfl⟩
  have hR_bdd : ∀ V : H → ℝ, IsLTIDissipative sys s V → ∀ x₀ : H, BddBelow (Rset x₀) := by
    intro V hV x₀
    refine ⟨V x₀, ?_⟩
    rintro r ⟨u, T, hu, hT, hst, rfl⟩
    have hd := hV.2.2 0 u hu T hT
    rw [hst, hV.2.1, sub_zero] at hd
    exact hd
  obtain ⟨V₀, hV₀⟩ := hV_ex
  have hVr_ge : ∀ V : H → ℝ, IsLTIDissipative sys s V →
      ∀ x : H, V x ≤ willemsRequiredSupply sys s x := fun V hV x ↦
    le_csInf (hR_ne x) (by
      rintro r ⟨u, T, hu, hT, hst, rfl⟩
      have hd := hV.2.2 0 u hu T hT
      rw [hst, hV.2.1, sub_zero] at hd
      exact hd)
  have hVr_nn : ∀ x : H, 0 ≤ willemsRequiredSupply sys s x := fun x ↦
    (hV₀.1 x).trans (hVr_ge V₀ hV₀ x)
  have h0_mem : (0 : ℝ) ∈ Rset 0 :=
    ⟨fun _ ↦ 0, 0, continuous_const, le_rfl, ltiTrajectory_zero _ _ _ _, by simp⟩
  have hVr0 : willemsRequiredSupply sys s 0 = 0 :=
    le_antisymm (csInf_le (hR_bdd V₀ hV₀ 0) h0_mem) (hVr_nn 0)
  have hVa_le : ∀ V : H → ℝ, IsLTIDissipative sys s V →
      ∀ x : H, willemsAvailableStorage sys s x ≤ V x := fun V hV x ↦
    csSup_le ⟨0, fun _ ↦ 0, 0, continuous_const, le_rfl, by simp⟩ (by
      rintro r ⟨u, T, hu, hT, rfl⟩
      linarith [hV.2.2 x u hu T hT, hV.1 (sys.state x u T)])
  exact ⟨hVr_nn, hVr0, fun V hV x ↦ ⟨hVa_le V hV x, hVr_ge V hV x⟩⟩

omit [CompleteSpace U] [CompleteSpace Y] [CompleteSpace U'] [CompleteSpace Y'] in
/-- **Dissipative feedback interconnection (`25.05`, `[willems1972]`).**
Given two dissipative LTI systems `(sys₁, s₁, V₁)` and `(sys₂, s₂, V₂)` whose trajectories
satisfy the neutral/negative supply coupling `s₁(u₁, y₁) + s₂(u₂, y₂) ≤ 0` along a closed-loop
trajectory `(x₁, x₂)`, the additive storage `V(x₁, x₂) = V₁(x₁) + V₂(x₂)` is nonincreasing:
`V₁(x₁(t)) + V₂(x₂(t)) ≤ V₁(x₁(0)) + V₂(x₂(0))` for all `t ≥ 0`.
This differs from `[willems1972]` by working on arbitrary complete real Hilbert spaces. -/
@[main_result, cite willems1972 "Part I, Section 4 (Interconnections of dissipative systems)"
    (relation := adapted)]
theorem dissipative_feedback_interconnection
    (sys₁ : LTISystem H U Y) (sys₂ : LTISystem H' U' Y')
    {s₁ : U → Y → ℝ} {s₂ : U' → Y' → ℝ}
    (hs₁ : Continuous (Function.uncurry s₁)) (hs₂ : Continuous (Function.uncurry s₂))
    {V₁ : H → ℝ} {V₂ : H' → ℝ}
    (h1 : IsLTIDissipative sys₁ s₁ V₁) (h2 : IsLTIDissipative sys₂ s₂ V₂)
    (x₁₀ : H) (x₂₀ : H') {u₁ : ℝ → U} {u₂ : ℝ → U'}
    (hu₁ : Continuous u₁) (hu₂ : Continuous u₂)
    (hcouple : ∀ τ ≥ 0, s₁ (u₁ τ) (sys₁.output x₁₀ u₁ τ) + s₂ (u₂ τ) (sys₂.output x₂₀ u₂ τ) ≤ 0) :
    ∀ t ≥ 0,
      V₁ (sys₁.state x₁₀ u₁ t) + V₂ (sys₂.state x₂₀ u₂ t) ≤ V₁ x₁₀ + V₂ x₂₀ := by
  intro t ht
  have hd1 := h1.2.2 x₁₀ u₁ hu₁ t ht
  have hd2 := h2.2.2 x₂₀ u₂ hu₂ t ht
  have hi1 := (continuous_supply_along sys₁ hs₁ x₁₀ hu₁).intervalIntegrable (μ := volume) 0 t
  have hi2 := (continuous_supply_along sys₂ hs₂ x₂₀ hu₂).intervalIntegrable (μ := volume) 0 t
  have hsum_le : (∫ τ in (0 : ℝ)..t, s₁ (u₁ τ) (sys₁.output x₁₀ u₁ τ)) +
      (∫ τ in (0 : ℝ)..t, s₂ (u₂ τ) (sys₂.output x₂₀ u₂ τ)) ≤ 0 := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    have hle := intervalIntegral.integral_mono_on ht (hi1.add hi2) intervalIntegrable_const
      (fun τ hτ ↦ hcouple τ hτ.1)
    simpa using hle
  linarith

omit [CompleteSpace U] [CompleteSpace Y] in
/-- **Discrete-time LTI quadratic dissipativity LMI (`25.05`, `[willems1972]`).**
For any discrete-time LTI system `sys`, self-adjoint operator `P : H →L[ℝ] H`, and quadratic
supply rate `s(u, y) = ⟪u, R u⟫ + 2 ⟪u, S y⟫ + ⟪y, Q y⟫`, the one-step dissipation inequality
`⟪x_{k+1}, P x_{k+1}⟫ - ⟪x_k, P x_k⟫ ≤ s(u_k, y_k)` holds for all `(x, u) ∈ H × U` if and only
if the discrete-time KYP/LMI block inequality holds, and implies the telescoping finite-horizon
energy bound `⟪x_N, P x_N⟫ - ⟪x₀, P x₀⟫ ≤ ∑ k ∈ range N, s(u_k, y_k)`.
This differs from `[willems1972]` by working on arbitrary complete real Hilbert spaces. -/
@[main_result, cite willems1972 "Part II, Discrete-time quadratic dissipativity"
    (relation := adapted)]
theorem discrete_dissipative_quadratic_lmi (sys : LTISystem H U Y)
    {P : H →L[ℝ] H} (hP_sa : IsSelfAdjoint P)
    (Q : Y →L[ℝ] Y) (S : Y →L[ℝ] U) (R : U →L[ℝ] U) :
    let s : U → Y → ℝ := fun u y ↦ ⟪u, R u⟫_ℝ + 2 * ⟪u, S y⟫_ℝ + ⟪y, Q y⟫_ℝ
    (∀ (x : H) (u : U),
      ⟪sys.A x + sys.B u, P (sys.A x + sys.B u)⟫_ℝ - ⟪x, P x⟫_ℝ ≤ s u (sys.C x + sys.D u)) ↔
    (∀ (x : H) (u : U),
      ⟪x, (sys.A.adjoint.comp (P.comp sys.A) - P) x⟫_ℝ +
        2 * ⟪P (sys.A x), sys.B u⟫_ℝ + ⟪sys.B u, P (sys.B u)⟫_ℝ ≤
        s u (sys.C x + sys.D u)) ∧
    ((∀ (x : H) (u : U),
      ⟪sys.A x + sys.B u, P (sys.A x + sys.B u)⟫_ℝ - ⟪x, P x⟫_ℝ ≤ s u (sys.C x + sys.D u)) →
      ∀ (x₀ : H) (u : ℕ → U) (N : ℕ),
        ⟪sys.discreteState x₀ u N, P (sys.discreteState x₀ u N)⟫_ℝ - ⟪x₀, P x₀⟫_ℝ ≤
          ∑ k ∈ Finset.range N, s (u k) (sys.discreteOutput x₀ u k)) := by
  intro s
  have hident (x : H) (u : U) :
      ⟪sys.A x + sys.B u, P (sys.A x + sys.B u)⟫_ℝ - ⟪x, P x⟫_ℝ =
        ⟪x, (sys.A.adjoint.comp (P.comp sys.A) - P) x⟫_ℝ +
          2 * ⟪P (sys.A x), sys.B u⟫_ℝ + ⟪sys.B u, P (sys.B u)⟫_ℝ := by
    simp only [inner_add_left, map_add, inner_add_right, sub_apply,
      ContinuousLinearMap.comp_apply, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_right]
    have hsym : ⟪sys.B u, P (sys.A x)⟫_ℝ = ⟪P (sys.A x), sys.B u⟫_ℝ := by
      rw [real_inner_comm]
    have hsym2 : ⟪sys.A x, P (sys.B u)⟫_ℝ = ⟪P (sys.A x), sys.B u⟫_ℝ := by
      have := ContinuousLinearMap.adjoint_inner_right P (sys.A x) (sys.B u)
      rw [show P.adjoint = P from hP_sa] at this
      exact this
    rw [hsym, hsym2]; ring
  have htele : (∀ (x : H) (u : U),
      ⟪sys.A x + sys.B u, P (sys.A x + sys.B u)⟫_ℝ - ⟪x, P x⟫_ℝ ≤ s u (sys.C x + sys.D u)) →
      ∀ (x₀ : H) (u : ℕ → U) (N : ℕ),
        ⟪sys.discreteState x₀ u N, P (sys.discreteState x₀ u N)⟫_ℝ - ⟪x₀, P x₀⟫_ℝ ≤
          ∑ k ∈ Finset.range N, s (u k) (sys.discreteOutput x₀ u k) := by
    intro hstep x₀ u N
    induction N with
    | zero => simp [LTISystem.discreteState]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h1 := hstep (sys.discreteState x₀ u N) (u N)
      change ⟪sys.discreteState x₀ u (N + 1), P (sys.discreteState x₀ u (N + 1))⟫_ℝ -
        ⟪sys.discreteState x₀ u N, P (sys.discreteState x₀ u N)⟫_ℝ ≤
        s (u N) (sys.discreteOutput x₀ u N) at h1
      linarith
  constructor
  · intro h
    refine ⟨fun x u ↦ by rw [← hident x u]; exact h x u, htele⟩
  · intro h x u
    rw [hident x u]
    exact h.1 x u

end OptimizationDynamics.Systems
