/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.FiniteHorizonCost
import OptimizationDynamics.Meta.Provenance

/-!
# Multi-Agent Controlled ODEs and Agent-Specific Cost Functionals (`19.01`–`19.02`)

This module defines continuous-time multi-agent differential games directly on arbitrary complete
real Banach spaces `E`, finite player index sets `ι`, and arbitrary measurable player control
spaces `U : ι → Type*`, reusing `ControlledCaratheodorySystem`, `existsUnique_controlToState`,
`controlToState_norm_sub_le`, `controlToState_concat`, `bolza_eq_mayer_reduction`,
`bolza_eq_lagrange_reduction`, `bolza_cost_concat_add`, and `bolza_cost_lipschitz_stability`:

1. **Multi-agent controlled ODEs (`19.01`):**
   - `MultiAgentControlledODE E U`: `N`-player Carathéodory–Lipschitz controlled ODE with
     player-specific admissible control sets `admissible i t ⊆ U i`.
   - `multi_agent_ode_exists_unique`: unique continuous Carathéodory trajectory for every
     jointly admissible open-loop control profile (`[bardi1997]`).
   - `multi_agent_ode_player_deviation_stability`: Grönwall sensitivity bound under unilateral
     player deviations `updatePlayer u i v` plus concatenation consistency (`[bardi1997]`).
2. **Agent-specific cost functionals (`19.02`):**
   - `agentCost`: player `i`'s finite-horizon Bolza cost `J_i(x₀, u)`.
   - `agent_cost_mayer_and_lagrange_reduction`: per-player Bolza-to-Mayer and Bolza-to-Lagrange
     reductions (`[yongzhou1999]`).
   - `agent_cost_concat_and_lipschitz_stability`: per-player switching-time additivity and joint
     Grönwall–Lipschitz stability in `(x₀, u)` (`[yongzhou1999]`).
   - `zero_sum_and_potential_agent_cost_structure`: exact zero-sum conservation `∑ i, J_i = 0` and
     exact differential potential identity `J_i(update u i v) - J_i(u) = Ψ(update u i v) - Ψ(u)`
     (`[yongzhou1999]`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace OptimizationDynamics.DifferentialGame

open OptimizationDynamics.OptimalControl

/-- A continuous-time multi-agent controlled Carathéodory–Lipschitz ODE on an arbitrary complete
real Banach space `E`, indexed by players `i : ι` with player-specific measurable control spaces
`U i` and admissible control sets `admissible i t ⊆ U i`. -/
structure MultiAgentControlledODE (E : Type*) {ι : Type*} (U : ι → Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [∀ i, MeasurableSpace (U i)] where
  /-- Initial time `a`. -/
  a : ℝ
  /-- Terminal time `b`. -/
  b : ℝ
  /-- Nonempty horizon `a ≤ b`. -/
  hab : a ≤ b
  /-- Player-specific admissible control sets `𝕌_i(t) ⊆ U i`. -/
  admissible : ∀ i, ℝ → Set (U i)
  /-- Joint dynamics `f(t, x, u)`. -/
  f : ℝ → E → (∀ i, U i) → E
  /-- Time-varying state Lipschitz modulus `k(t)`. -/
  k : ℝ → ℝ
  /-- Time-dependent `L¹` envelope `g(t)` for `f(t, 0, u)`. -/
  g : ℝ → ℝ
  /-- Integrability of the spatial Lipschitz modulus. -/
  hk_int : IntegrableOn k (Icc a b)
  /-- Nonnegativity a.e. of `k`. -/
  hk_nn : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t
  /-- Integrability of the zero-state envelope. -/
  hg_int : IntegrableOn g (Icc a b)
  /-- Strong measurability of `t ↦ f t x (u t)` for fixed `x` and jointly admissible `u`. -/
  hf_meas : ∀ x {u : ℝ → ∀ i, U i},
    IsOpenLoopAdmissible (fun t ↦ Set.univ.pi fun i ↦ admissible i t) a b u →
    AEStronglyMeasurable (fun t ↦ f t x (u t)) (volume.restrict (Icc a b))
  /-- Integrable bound on `f(t, 0, u)` over jointly admissible controls. -/
  hf_bound : ∀ᵐ t ∂volume.restrict (Icc a b),
    ∀ u₀ ∈ Set.univ.pi fun i ↦ admissible i t, ‖f t 0 u₀‖ ≤ g t
  /-- Uniform spatial Lipschitz condition over jointly admissible controls. -/
  hf_lip : ∀ᵐ t ∂volume.restrict (Icc a b),
    ∀ u₀ ∈ Set.univ.pi fun i ↦ admissible i t, ∀ x y,
      ‖f t x u₀ - f t y u₀‖ ≤ k t * ‖x - y‖

namespace MultiAgentControlledODE

variable {E ι : Type*} {U : ι → Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [∀ i, MeasurableSpace (U i)]
  (G : MultiAgentControlledODE E U)

/-- View the multi-agent controlled ODE as a single `ControlledCaratheodorySystem` over the joint
control space `∀ i, U i`. -/
def toSystem : ControlledCaratheodorySystem E (∀ i, U i) where
  f := G.f
  a := G.a
  b := G.b
  k := G.k
  g := G.g
  admissible t := Set.univ.pi fun i ↦ G.admissible i t
  hab := G.hab
  hk_int := G.hk_int
  hk_nn := G.hk_nn
  hg_int := G.hg_int
  hf_meas := G.hf_meas
  hf_bound := G.hf_bound
  hf_lip := G.hf_lip

/-- Product admissibility: a joint profile `u : ℝ → ∀ i, U i` is admissible iff every player's
marginal control `t ↦ u t i` is admissible. -/
theorem jointAdmissible_iff [Countable ι] {u : ℝ → ∀ i, U i} :
    IsOpenLoopAdmissible G.toSystem.admissible G.a G.b u ↔
      ∀ i, IsOpenLoopAdmissible (G.admissible i) G.a G.b (fun t ↦ u t i) := by
  constructor
  · rintro ⟨hm, hae⟩ i
    refine ⟨(measurable_pi_apply i).comp hm, hae.mono fun t ht ↦ ht i (Set.mem_univ i)⟩
  · intro h
    refine ⟨measurable_pi_iff.mpr fun i ↦ (h i).1, ?_⟩
    have hae : ∀ᵐ t ∂volume.restrict (Icc G.a G.b), ∀ i, u t i ∈ G.admissible i t :=
      ae_all_iff.mpr fun i ↦ (h i).2
    exact hae.mono fun t ht i _ ↦ ht i

/-- Unilateral deviation replacing player `i`'s open-loop control in profile `u` by `v`. -/
def updatePlayer [DecidableEq ι] (u : ℝ → ∀ j, U j) (i : ι) (v : ℝ → U i) :
    ℝ → ∀ j, U j :=
  fun t ↦ Function.update (u t) i (v t)

/-- Unilateral deviation preserves joint admissibility. -/
theorem updatePlayer_admissible [Countable ι] [DecidableEq ι]
    {u : ℝ → ∀ j, U j} (hu : IsOpenLoopAdmissible G.toSystem.admissible G.a G.b u)
    {i : ι} {v : ℝ → U i} (hv : IsOpenLoopAdmissible (G.admissible i) G.a G.b v) :
    IsOpenLoopAdmissible G.toSystem.admissible G.a G.b (updatePlayer u i v) := by
  rw [G.jointAdmissible_iff] at hu ⊢
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [updatePlayer, Function.update_self] using hv
  · simpa only [updatePlayer, Function.update_of_ne hj] using hu j

/-- Player `i`'s finite-horizon Bolza cost functional `J_i(x₀, u)` along the unique trajectory
induced by a jointly admissible open-loop profile `u`. -/
def agentCost [CompleteSpace E] (L : ∀ _i : ι, ℝ → E → (∀ j, U j) → ℝ)
    (Φ : ι → E → ℝ) (x₀ : E) {u : ℝ → ∀ j, U j}
    (hu : IsOpenLoopAdmissible G.toSystem.admissible G.a G.b u) (i : ι) : ℝ :=
  reducedBolzaCost G.toSystem (L i) (Φ i) x₀ hu

end MultiAgentControlledODE

section WellPosedness

variable {E ι : Type*} {U : ι → Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [∀ i, MeasurableSpace (U i)]

/-- **Well-posedness of multi-agent controlled ODEs (`19.01`, [bardi1997]).**
On an arbitrary complete real Banach space `E`, for every jointly admissible open-loop control
profile `u : ℝ → ∀ i, U i` and initial state `x₀ ∈ E`, there exists a unique continuous
Carathéodory integral trajectory solving
`x(t) = x₀ + ∫ s in a..t, f s (x s) (u s)` for all `t ∈ [a, b]`.
This differs from [bardi1997] by holding on arbitrary complete real Banach spaces with
player-specific measurable control spaces via `existsUnique_controlToState`. -/
@[main_result, cite bardi1997 "Chapter VIII, multi-agent controlled Caratheodory ODE existence"
  (relation := adapted)]
theorem multi_agent_ode_exists_unique (G : MultiAgentControlledODE E U)
    (x₀ : E) {u : ℝ → ∀ i, U i}
    (hu : IsOpenLoopAdmissible G.toSystem.admissible G.a G.b u) :
    ∃! x : C(Icc G.a G.b, E), ∀ t : Icc G.a G.b,
      x t = x₀ + ∫ s in G.a..(t : ℝ), G.f s (IccExtend G.hab x s) (u s) :=
  G.toSystem.existsUnique_controlToState x₀ hu

/-- **Unilateral deviation stability and concatenation (`19.01`, [bardi1997]).**
On an arbitrary complete real Banach space `E`, when player `i` deviates unilaterally from `u` to
`v` (producing `u' = updatePlayer u i v`), the state trajectory deviation satisfies the exact
Grönwall bound
`‖x_{u'}(t) - x_u(t)‖ ≤ (∫ s in a..t, ‖f s (x_u s) (u' s) - f s (x_u s) (u s)‖) * exp(∫_a^t k)`,
and concatenating `u` and `v` at any switching time `τ ∈ [a, b]` matches `x_u` identically on
`[a, τ]`. This differs from [bardi1997] by proving the Banach-space Grönwall deviation estimate
directly from `controlToState_norm_sub_le` and `controlToState_concat`. -/
@[main_result, cite bardi1997 "Chapter VIII, Gronwall stability under unilateral deviations"
  (relation := adapted)]
theorem multi_agent_ode_player_deviation_stability [Countable ι] [DecidableEq ι]
    (G : MultiAgentControlledODE E U) (x₀ : E)
    {u : ℝ → ∀ j, U j} (hu : IsOpenLoopAdmissible G.toSystem.admissible G.a G.b u)
    {i : ι} {v : ℝ → U i} (hv : IsOpenLoopAdmissible (G.admissible i) G.a G.b v)
    {t τ : ℝ} (ht : t ∈ Icc G.a G.b) (hτ : τ ∈ Icc G.a G.b) :
    let u' := MultiAgentControlledODE.updatePlayer u i v
    let hu' := G.updatePlayer_admissible hu hv
    let w := switchControl (Ioc τ G.b) u u'
    let hw : IsOpenLoopAdmissible G.toSystem.admissible G.a G.b w :=
      isOpenLoopAdmissible_switch measurableSet_Ioc hu hu'
    ‖G.toSystem.state x₀ hu' t - G.toSystem.state x₀ hu t‖ ≤
      (∫ s in G.a..t,
        ‖G.f s (G.toSystem.state x₀ hu s) (u' s) -
          G.f s (G.toSystem.state x₀ hu s) (u s)‖) *
        Real.exp (∫ s in G.a..t, G.k s) ∧
    EqOn (G.toSystem.state x₀ hw) (G.toSystem.state x₀ hu) (Icc G.a τ) := by
  intro u' hu' w hw
  have hstab := G.toSystem.controlToState_norm_sub_le x₀ x₀ hu' hu ht
  simp only [sub_self, norm_zero, zero_add] at hstab
  exact ⟨hstab, (G.toSystem.controlToState_concat x₀ hτ hu hu').1⟩

end WellPosedness

section AgentCosts

variable {E ι : Type*} {U : ι → Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [∀ i, MeasurableSpace (U i)]

/-- **Per-player Bolza-to-Mayer and Bolza-to-Lagrange reductions (`19.02`, [yongzhou1999]).**
On an arbitrary complete real Banach space `E`, for every agent `i` and jointly admissible profile
`u`:
1. augmenting the state by player `i`'s running-cost accumulator
   `z_i(t) = ∫ s in a..t, L i s (x_u s) (u s)` yields an absolutely continuous trajectory in `E × ℝ`
   whose pure Mayer terminal cost `Φ i (x_u b) + z_i b` equals `G.agentCost L Φ x₀ hu i`;
2. if `Φ i` is `C¹`, the fundamental theorem of calculus converts `G.agentCost L Φ x₀ hu i` into
   `Φ i x₀` plus the pure Lagrange integral of `L i + fderiv ℝ (Φ i) · f`.
This differs from [yongzhou1999] by holding on arbitrary complete real Banach spaces directly via
`bolza_eq_mayer_reduction` and `bolza_eq_lagrange_reduction`. -/
@[main_result, cite yongzhou1999 "Chapter 3, agent-specific Bolza-to-Mayer reduction"
  (relation := adapted)]
theorem agent_cost_mayer_and_lagrange_reduction (G : MultiAgentControlledODE E U)
    (L : ∀ _i : ι, ℝ → E → (∀ j, U j) → ℝ) (Φ : ι → E → ℝ)
    (x₀ : E) {u : ℝ → ∀ j, U j}
    (hu : IsOpenLoopAdmissible G.toSystem.admissible G.a G.b u) (i : ι)
    (hL_int : IntegrableOn (fun t ↦ L i t (G.toSystem.state x₀ hu t) (u t))
      (Icc G.a G.b) volume) :
    let x := G.toSystem.state x₀ hu
    let z : ℝ → ℝ := fun t ↦ ∫ s in G.a..t, L i s (x s) (u s)
    let Φ_aug : E × ℝ → ℝ := fun p ↦ Φ i p.1 + p.2
    let L_mod : ℝ → E → (∀ j, U j) → ℝ := fun t y v ↦ L i t y v + fderiv ℝ (Φ i) y (G.f t y v)
    (z G.a = 0 ∧
      AbsolutelyContinuousOnInterval (fun t ↦ (x t, z t)) G.a G.b ∧
      (∀ᵐ t ∂volume.restrict (Icc G.a G.b),
        HasDerivAt (fun r ↦ (x r, z r)) (G.f t (x t) (u t), L i t (x t) (u t)) t) ∧
      G.agentCost L Φ x₀ hu i = mayerCost Φ_aug G.b (fun t ↦ (x t, z t))) ∧
    (ContDiff ℝ 1 (Φ i) →
      G.agentCost L Φ x₀ hu i = Φ i x₀ + lagrangeCost L_mod G.a G.b x u) :=
  ⟨bolza_eq_mayer_reduction G.toSystem (L i) (Φ i) x₀ hu hL_int,
    fun hΦ ↦ bolza_eq_lagrange_reduction G.toSystem (L i) hΦ x₀ hu hL_int⟩

/-- **Per-player switching additivity and Lipschitz stability (`19.02`, [yongzhou1999]).**
On an arbitrary complete real Banach space `E`, for any player `i`:
1. concatenating profiles `u` and `v` at `τ ∈ [a, b]` decomposes player `i`'s Bolza cost into
   `lagrangeCost (L i) a τ (x_u) u + bolzaCost (L i) (Φ i) τ b (x_w) v`;
2. for `L_Φ`-Lipschitz terminal cost and `L_x`-state-Lipschitz running cost, player `i`'s cost
   satisfies the exact joint Grönwall–Lipschitz stability bound in `(x₀, y₀, u, v)`.
This differs from [yongzhou1999] by reusing `bolza_cost_concat_add` and
`bolza_cost_lipschitz_stability` on arbitrary complete real Banach spaces. -/
@[main_result, cite yongzhou1999 "Chapter 3, agent cost additivity and stability"
  (relation := adapted)]
theorem agent_cost_concat_and_lipschitz_stability (G : MultiAgentControlledODE E U)
    (L : ∀ _i : ι, ℝ → E → (∀ j, U j) → ℝ) (Φ : ι → E → ℝ) (i : ι)
    {L_Φ : ℝ} {L_x : ℝ → ℝ}
    (hL_Φ_nn : 0 ≤ L_Φ)
    (hΦ_lip : ∀ x y, |Φ i x - Φ i y| ≤ L_Φ * ‖x - y‖)
    (hLx_int : IntegrableOn L_x (Icc G.a G.b) volume)
    (hLx_nn : ∀ᵐ t ∂volume.restrict (Icc G.a G.b), 0 ≤ L_x t)
    (hL_xlip : ∀ᵐ t ∂volume.restrict (Icc G.a G.b),
      ∀ u₀ ∈ G.toSystem.admissible t, ∀ x y, |L i t x u₀ - L i t y u₀| ≤ L_x t * ‖x - y‖)
    (x₀ y₀ : E) {u v : ℝ → ∀ j, U j}
    (hu : IsOpenLoopAdmissible G.toSystem.admissible G.a G.b u)
    (hv : IsOpenLoopAdmissible G.toSystem.admissible G.a G.b v)
    (hLu_int : IntegrableOn (fun t ↦ L i t (G.toSystem.state x₀ hu t) (u t))
      (Icc G.a G.b) volume)
    (hLv_int : IntegrableOn (fun t ↦ L i t (G.toSystem.state y₀ hv t) (v t))
      (Icc G.a G.b) volume)
    (hres_int : IntegrableOn
      (fun t ↦ |L i t (G.toSystem.state y₀ hv t) (u t) -
        L i t (G.toSystem.state y₀ hv t) (v t)|)
      (Icc G.a G.b) volume) :
    (∀ {τ : ℝ} (_hτ : τ ∈ Icc G.a G.b),
      let w := switchControl (Ioc τ G.b) u v
      have hw : IsOpenLoopAdmissible G.toSystem.admissible G.a G.b w :=
        isOpenLoopAdmissible_switch measurableSet_Ioc hu hv
      IntegrableOn (fun t ↦ L i t (G.toSystem.state x₀ hw t) (w t)) (Icc G.a G.b) volume →
      G.agentCost L Φ x₀ hw i =
        lagrangeCost (L i) G.a τ (G.toSystem.state x₀ hu) u +
          bolzaCost (L i) (Φ i) τ G.b (G.toSystem.state x₀ hw) v) ∧
    |G.agentCost L Φ x₀ hu i - G.agentCost L Φ y₀ hv i| ≤
      (L_Φ + ∫ t in G.a..G.b, L_x t) *
        Real.exp (∫ t in G.a..G.b, G.k t) *
        (‖x₀ - y₀‖ + ∫ t in G.a..G.b,
          ‖G.f t (G.toSystem.state y₀ hv t) (u t) -
            G.f t (G.toSystem.state y₀ hv t) (v t)‖) +
        ∫ t in G.a..G.b,
          |L i t (G.toSystem.state y₀ hv t) (u t) -
            L i t (G.toSystem.state y₀ hv t) (v t)| :=
  ⟨fun hτ hLw ↦ bolza_cost_concat_add G.toSystem (L i) (Φ i) x₀ hτ hu hv hLw,
    bolza_cost_lipschitz_stability G.toSystem hL_Φ_nn hΦ_lip hLx_int hLx_nn hL_xlip
      x₀ y₀ hu hv hLu_int hLv_int hres_int⟩

/-- **Zero-sum and exact potential structure for agent-specific costs (`19.02`, [yongzhou1999]).**
On an arbitrary complete real Banach space `E` with finite player set `ι`:
1. **Zero-sum conservation:** if `∑ i, L i t x u = 0` a.e. along `x_u` and `∑ i, Φ i (x_u b) = 0`,
   then `∑ i, G.agentCost L Φ x₀ hu i = 0`.
2. **Exact differential potential identity:** if a player's running cost decomposes as
   `L i t x u = L_pot t x u + L_rem t u` where `L_rem t (updatePlayer u i v t) = L_rem t u` a.e.
   and `Φ i = Φ_pot`, then for any unilateral deviation `v` of player `i`,
   `G.agentCost L Φ x₀ hu' i - G.agentCost L Φ x₀ hu i =`
   `reducedBolzaCost G.toSystem L_pot Φ_pot x₀ hu' - reducedBolzaCost G.toSystem L_pot Φ_pot x₀ hu`.
This differs from [yongzhou1999] by proving both structural identities directly over arbitrary
complete real Banach spaces and finite player sets `ι`. -/
@[main_result, cite yongzhou1999 "Chapter 4, zero-sum and potential differential game costs"
  (relation := adapted)]
theorem zero_sum_and_potential_agent_cost_structure [Fintype ι] [DecidableEq ι]
    (G : MultiAgentControlledODE E U)
    (L : ∀ _i : ι, ℝ → E → (∀ j, U j) → ℝ) (Φ : ι → E → ℝ)
    (x₀ : E) {u : ℝ → ∀ j, U j}
    (hu : IsOpenLoopAdmissible G.toSystem.admissible G.a G.b u)
    (hL_int : ∀ i, IntegrableOn (fun t ↦ L i t (G.toSystem.state x₀ hu t) (u t))
      (Icc G.a G.b) volume)
    (hsum_L : ∀ᵐ t ∂volume.restrict (Icc G.a G.b),
      ∑ i : ι, L i t (G.toSystem.state x₀ hu t) (u t) = 0)
    (hsum_Φ : ∑ i : ι, Φ i (G.toSystem.state x₀ hu G.b) = 0) :
    (∑ i : ι, G.agentCost L Φ x₀ hu i = 0) ∧
    (∀ (i : ι) (L_pot : ℝ → E → (∀ j, U j) → ℝ) (Φ_pot : E → ℝ)
      (L_rem : ℝ → (∀ j, U j) → ℝ) {v : ℝ → U i}
      (hv : IsOpenLoopAdmissible (G.admissible i) G.a G.b v),
      let u' := MultiAgentControlledODE.updatePlayer u i v
      let hu' := G.updatePlayer_admissible hu hv
      (∀ t x w, L i t x w = L_pot t x w + L_rem t w) →
      Φ i = Φ_pot →
      (∀ t, L_rem t (u' t) = L_rem t (u t)) →
      IntegrableOn (fun t ↦ L_pot t (G.toSystem.state x₀ hu t) (u t)) (Icc G.a G.b) volume →
      IntegrableOn (fun t ↦ L_pot t (G.toSystem.state x₀ hu' t) (u' t)) (Icc G.a G.b) volume →
      IntegrableOn (fun t ↦ L_rem t (u t)) (Icc G.a G.b) volume →
      G.agentCost L Φ x₀ hu' i - G.agentCost L Φ x₀ hu i =
        reducedBolzaCost G.toSystem L_pot Φ_pot x₀ hu' -
          reducedBolzaCost G.toSystem L_pot Φ_pot x₀ hu) := by
  have hzs : ∑ i : ι, G.agentCost L Φ x₀ hu i = 0 := by
    have hsum_int : ∑ i : ι,
        ∫ t in G.toSystem.a..G.toSystem.b, L i t (G.toSystem.state x₀ hu t) (u t) = 0 := by
      have hI : ∀ i, IntervalIntegrable
          (fun t ↦ L i t (G.toSystem.state x₀ hu t) (u t)) volume G.toSystem.a G.toSystem.b :=
        fun i ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le G.toSystem.hab).mpr (hL_int i)
      rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hI i]
      have h0 : ∫ t in G.toSystem.a..G.toSystem.b,
          ∑ i : ι, L i t (G.toSystem.state x₀ hu t) (u t) =
          ∫ _t in G.toSystem.a..G.toSystem.b, (0 : ℝ) := by
        rw [intervalIntegral.integral_of_le G.toSystem.hab,
          intervalIntegral.integral_of_le G.toSystem.hab]
        have hsub : Ioc G.toSystem.a G.toSystem.b ⊆ Icc G.toSystem.a G.toSystem.b :=
          Ioc_subset_Icc_self
        exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hsum_L)
      simpa using h0
    dsimp only [MultiAgentControlledODE.agentCost, reducedBolzaCost, bolzaCost]
    rw [Finset.sum_add_distrib, hsum_int, add_zero]
    exact hsum_Φ
  refine ⟨hzs, ?_⟩
  intro i L_pot Φ_pot L_rem v hv u' hu' hL_dec hΦ_eq hrem_eq hLp_u hLp_u' hLr_int
  have hI_pu : IntervalIntegrable
      (fun t ↦ L_pot t (G.toSystem.state x₀ hu t) (u t)) volume G.toSystem.a G.toSystem.b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le G.toSystem.hab).mpr hLp_u
  have hI_pu' : IntervalIntegrable
      (fun t ↦ L_pot t (G.toSystem.state x₀ hu' t) (u' t)) volume G.toSystem.a G.toSystem.b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le G.toSystem.hab).mpr hLp_u'
  have hI_r : IntervalIntegrable (fun t ↦ L_rem t (u t)) volume G.toSystem.a G.toSystem.b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le G.toSystem.hab).mpr hLr_int
  have h1 : G.agentCost L Φ x₀ hu i =
      reducedBolzaCost G.toSystem L_pot Φ_pot x₀ hu +
        ∫ t in G.toSystem.a..G.toSystem.b, L_rem t (u t) := by
    dsimp only [MultiAgentControlledODE.agentCost, reducedBolzaCost, bolzaCost]
    have hcongr : ∫ t in G.toSystem.a..G.toSystem.b, L i t (G.toSystem.state x₀ hu t) (u t) =
        ∫ t in G.toSystem.a..G.toSystem.b,
          (L_pot t (G.toSystem.state x₀ hu t) (u t) + L_rem t (u t)) :=
      intervalIntegral.integral_congr fun t _ ↦ hL_dec t _ _
    rw [hΦ_eq, hcongr, intervalIntegral.integral_add hI_pu hI_r]; ring
  have h2 : G.agentCost L Φ x₀ hu' i =
      reducedBolzaCost G.toSystem L_pot Φ_pot x₀ hu' +
        ∫ t in G.toSystem.a..G.toSystem.b, L_rem t (u t) := by
    dsimp only [MultiAgentControlledODE.agentCost, reducedBolzaCost, bolzaCost]
    have hcongr : ∫ t in G.toSystem.a..G.toSystem.b, L i t (G.toSystem.state x₀ hu' t) (u' t) =
        ∫ t in G.toSystem.a..G.toSystem.b,
          (L_pot t (G.toSystem.state x₀ hu' t) (u' t) + L_rem t (u t)) :=
      intervalIntegral.integral_congr fun t _ ↦ by rw [hL_dec t _ _, hrem_eq t]
    rw [hΦ_eq, hcongr, intervalIntegral.integral_add hI_pu' hI_r]; ring
  linarith

end AgentCosts

end OptimizationDynamics.DifferentialGame
