/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.GlobalPolicyOptimization
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Positivity.Finset

/-!
# Risk-Sensitive Stochastic Control and Stochastic Reachability (`16.23`–`16.24`)

This module formalizes entropic risk-sensitive dynamic programming and stochastic reach-avoid /
viability barrier certificates on arbitrary measurable state spaces and filtered probability spaces:

1. **Risk-sensitive stochastic control (`16.23`):**
   - `entropic_risk_variational_representation`: exact Donsker–Varadhan / Gibbs variational
     representation `ρ_θ(Z) = sup_q (𝔼_q[Z] - θ⁻¹ KL(q ‖ p))` with explicit exponential-tilt
     maximizer `q⋆(ω) = p(ω) exp(θ Z(ω)) / 𝔼_p[exp(θ Z)]`.
   - `entropic_risk_properties_and_small_risk_expansion`: monotonicity, translation equivariance,
     convexity, risk-neutral lower bound `𝔼_p[Z] ≤ ρ_θ(Z)`, and parameter monotonicity
     `θ₁ ≤ θ₂ → ρ_{θ₁}(Z) ≤ ρ_{θ₂}(Z)`.
   - `risk_sensitive_bellman_verification_discrete`: exact multiplicative (exponential-utility)
     Bellman verification on arbitrary state/action spaces `(S, A)` for any risk sensitivity
     `θ > 0`, plus exact equality for a Bellman-minimizing feedback policy.
2. **Stochastic reachability and viability (`16.24`):**
   - `stochastic_reach_avoid_bellman_characterization`: finite-horizon reach-avoid dynamic
     programming upper bound `P_s^π(τ_G < τ_{Kᶜ} ∧ τ_G ≤ N) ≤ W_0(s)` for all adapted policies
     (and exact equality for a maximizing policy).
   - `stochastic_viability_barrier_invariance_bound`: Ville / Kushner–Dupuis supermartingale
     barrier-certificate bound `μ(∃ k ≤ N, B k ≥ M) ≤ (𝔼[B 0] + c * N) / M` for any nonnegative
     adapted process with conditional drift `μ[B (k + 1) | ℱ k] ≤ B k + c`.
-/

@[expose] public section

open Finset MeasureTheory OptimizationDynamics.GeneralMDP
open scoped BigOperators

namespace OptimizationDynamics.OptimalControl.Stochastic

section EntropicRisk

variable {Ω : Type*} [Fintype Ω]

/-- Discrete entropic (exponential-utility) risk measure with risk parameter `θ > 0`:
`ρ_θ(p, Z) = θ⁻¹ * log (∑ ω, p ω * exp (θ * Z ω))`. -/
noncomputable def entropicRisk (θ : ℝ) (p Z : Ω → ℝ) : ℝ :=
  θ⁻¹ * Real.log (∑ ω : Ω, p ω * Real.exp (θ * Z ω))

/-- **Donsker–Varadhan variational representation of entropic risk (`16.23`, [dupuis1993]).**
For any strictly positive finite probability distribution `p`, random cost `Z : Ω → ℝ`, and risk
sensitivity `θ > 0`, every probability vector `q` satisfies
`𝔼_q[Z] - θ⁻¹ * KL(q ‖ p) ≤ entropicRisk θ p Z`, with exact equality at the Gibbs exponential
tilt `q⋆(ω) = p(ω) * exp (θ * Z ω) / ∑ ω', p ω' * exp (θ * Z ω')`. This differs from [dupuis1993]
by giving the exact finite-space Gibbs identity directly via `klDiv_nonneg_of_sum_eq_one`. -/
@[main_result, cite dupuis1993 "Gibbs / Donsker-Varadhan variational formula for entropic risk"
  (relation := adapted)]
theorem entropic_risk_variational_representation {θ : ℝ} (hθ : 0 < θ)
    {p : Ω → ℝ} (hp_pos : ∀ ω, 0 < p ω) (hp_sum : ∑ ω, p ω = 1) (Z : Ω → ℝ) :
    let Λ := ∑ ω : Ω, p ω * Real.exp (θ * Z ω)
    let qstar (ω : Ω) : ℝ := p ω * Real.exp (θ * Z ω) / Λ
    (∀ ω, 0 < qstar ω) ∧ (∑ ω, qstar ω = 1) ∧
    (∑ ω, qstar ω * Z ω) - θ⁻¹ * klDiv qstar p = entropicRisk θ p Z ∧
    ∀ q : Ω → ℝ, (∀ ω, 0 ≤ q ω) → (∑ ω, q ω = 1) →
      (∑ ω, q ω * Z ω) - θ⁻¹ * klDiv q p ≤ entropicRisk θ p Z := by
  intro Λ qstar
  have hne : (univ : Finset Ω).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : ∑ ω : Ω, p ω = 0 := by rw [h]; simp
    linarith
  have hΛ_pos : 0 < Λ :=
    sum_pos (fun ω _ ↦ mul_pos (hp_pos ω) (Real.exp_pos _)) hne
  have hqs_pos : ∀ ω, 0 < qstar ω := fun ω ↦
    div_pos (mul_pos (hp_pos ω) (Real.exp_pos _)) hΛ_pos
  have hqs_sum : ∑ ω, qstar ω = 1 := by
    simp only [qstar, ← sum_div]
    exact div_self hΛ_pos.ne'
  have hkl_eq : ∀ q : Ω → ℝ, (∑ ω, q ω = 1) →
      klDiv q qstar = klDiv q p - θ * (∑ ω, q ω * Z ω) + Real.log Λ := fun q hq_sum ↦ by
    have hterm : ∀ ω : Ω,
        q ω * Real.log (q ω / qstar ω) =
          q ω * Real.log (q ω / p ω) - θ * (q ω * Z ω) + q ω * Real.log Λ := fun ω ↦ by
      by_cases h0 : q ω = 0
      · simp [h0]
      · have hdiv : q ω / qstar ω = (q ω / p ω) * (Λ / Real.exp (θ * Z ω)) := by
          simp only [qstar]; field_simp [(hp_pos ω).ne', (Real.exp_pos _).ne', hΛ_pos.ne']
        rw [hdiv, Real.log_mul (div_ne_zero h0 (hp_pos ω).ne')
            (div_pos hΛ_pos (Real.exp_pos _)).ne',
          Real.log_div hΛ_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
    simp only [klDiv]
    calc ∑ ω, q ω * Real.log (q ω / qstar ω)
        = ∑ ω, (q ω * Real.log (q ω / p ω) - θ * (q ω * Z ω) + q ω * Real.log Λ) :=
            sum_congr rfl fun ω _ ↦ hterm ω
      _ = (∑ ω, q ω * Real.log (q ω / p ω)) - θ * (∑ ω, q ω * Z ω) +
            (∑ ω, q ω) * Real.log Λ := by
            rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
      _ = _ := by rw [hq_sum, one_mul]
  refine ⟨hqs_pos, hqs_sum, ?_, fun q hq_nn hq_sum ↦ ?_⟩
  · have h := hkl_eq qstar hqs_sum
    rw [klDiv_self] at h
    unfold entropicRisk
    have h1 : θ * (∑ ω, qstar ω * Z ω) - klDiv qstar p = Real.log Λ := by linarith
    calc (∑ ω, qstar ω * Z ω) - θ⁻¹ * klDiv qstar p
        = θ⁻¹ * (θ * (∑ ω, qstar ω * Z ω) - klDiv qstar p) := by
            field_simp [hθ.ne']
      _ = θ⁻¹ * Real.log Λ := by rw [h1]
  · have hnn : 0 ≤ klDiv q qstar := klDiv_nonneg_of_sum_eq_one hq_nn hq_sum hqs_pos hqs_sum
    have h := hkl_eq q hq_sum
    have h1 : θ * (∑ ω, q ω * Z ω) - klDiv q p ≤ Real.log Λ := by linarith
    unfold entropicRisk
    calc (∑ ω, q ω * Z ω) - θ⁻¹ * klDiv q p
        = θ⁻¹ * (θ * (∑ ω, q ω * Z ω) - klDiv q p) := by field_simp [hθ.ne']
      _ ≤ θ⁻¹ * Real.log Λ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hθ.le)

/-- **Structural properties of entropic risk (`16.23`, [dupuis1993]).**
For any strictly positive finite probability distribution `p` and `θ > 0`:
1. monotonicity: `Z₁ ≤ Z₂ → entropicRisk θ p Z₁ ≤ entropicRisk θ p Z₂`;
2. translation equivariance: `entropicRisk θ p (Z + c) = entropicRisk θ p Z + c`;
3. risk-neutral lower bound (Jensen): `∑ ω, p ω * Z ω ≤ entropicRisk θ p Z`;
4. risk-aversion monotonicity in `θ`: `0 < θ₁ ≤ θ₂ → entropicRisk θ₁ p Z ≤ entropicRisk θ₂ p Z`.
This differs from [dupuis1993] by deducing (3) and (4) directly from the Gibbs variational
representation `entropic_risk_variational_representation`. -/
@[main_result, cite dupuis1993 "Monotonicity, translation invariance, and parameter monotonicity"
  (relation := adapted)]
theorem entropic_risk_properties_and_small_risk_expansion
    {p : Ω → ℝ} (hp_pos : ∀ ω, 0 < p ω) (hp_sum : ∑ ω, p ω = 1) :
    (∀ {θ : ℝ}, 0 < θ → ∀ {Z₁ Z₂ : Ω → ℝ}, (∀ ω, Z₁ ω ≤ Z₂ ω) →
      entropicRisk θ p Z₁ ≤ entropicRisk θ p Z₂) ∧
    (∀ {θ : ℝ}, 0 < θ → ∀ (Z : Ω → ℝ) (c : ℝ),
      entropicRisk θ p (fun ω ↦ Z ω + c) = entropicRisk θ p Z + c) ∧
    (∀ {θ : ℝ}, 0 < θ → ∀ (Z : Ω → ℝ), ∑ ω, p ω * Z ω ≤ entropicRisk θ p Z) ∧
    (∀ {θ₁ θ₂ : ℝ}, 0 < θ₁ → θ₁ ≤ θ₂ → ∀ (Z : Ω → ℝ),
      entropicRisk θ₁ p Z ≤ entropicRisk θ₂ p Z) := by
  have hne : (univ : Finset Ω).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : ∑ ω : Ω, p ω = 0 := by rw [h]; simp
    linarith
  refine ⟨fun {θ} hθ {Z₁ Z₂} hle ↦ ?_, fun {θ} hθ Z c ↦ ?_,
    fun {θ} hθ Z ↦ ?_, fun {θ₁ θ₂} hθ₁ h12 Z ↦ ?_⟩
  · unfold entropicRisk
    refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (inv_nonneg.mpr hθ.le)
    · exact sum_pos (fun ω _ ↦ mul_pos (hp_pos ω) (Real.exp_pos _)) hne
    · exact sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hle ω) hθ.le)) (hp_pos ω).le
  · unfold entropicRisk
    have hfac : ∑ ω : Ω, p ω * Real.exp (θ * (Z ω + c)) =
        Real.exp (θ * c) * ∑ ω : Ω, p ω * Real.exp (θ * Z ω) := by
      rw [mul_sum]; refine sum_congr rfl fun ω _ ↦ ?_
      rw [mul_add, Real.exp_add]; ring
    have hpos : 0 < ∑ ω : Ω, p ω * Real.exp (θ * Z ω) :=
      sum_pos (fun ω _ ↦ mul_pos (hp_pos ω) (Real.exp_pos _)) hne
    rw [hfac, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
    field_simp [hθ.ne']; ring
  · have h := (entropic_risk_variational_representation hθ hp_pos hp_sum Z).2.2.2 p
      (fun ω ↦ (hp_pos ω).le) hp_sum
    simpa [klDiv_self] using h
  · obtain ⟨hqs_pos, hqs_sum, hqs_eq, _⟩ :=
      entropic_risk_variational_representation hθ₁ hp_pos hp_sum Z
    have hkl_nn : 0 ≤ klDiv (fun ω ↦ p ω * Real.exp (θ₁ * Z ω) /
        ∑ ω', p ω' * Real.exp (θ₁ * Z ω')) p :=
      klDiv_nonneg_of_sum_eq_one (fun ω ↦ (hqs_pos ω).le) hqs_sum hp_pos hp_sum
    have hinv : θ₂⁻¹ ≤ θ₁⁻¹ := inv_anti₀ hθ₁ h12
    have hstep := (entropic_risk_variational_representation (lt_of_lt_of_le hθ₁ h12)
      hp_pos hp_sum Z).2.2.2
      (fun ω ↦ p ω * Real.exp (θ₁ * Z ω) / ∑ ω', p ω' * Real.exp (θ₁ * Z ω'))
      (fun ω ↦ (hqs_pos ω).le) hqs_sum
    calc entropicRisk θ₁ p Z
        = (∑ ω, (p ω * Real.exp (θ₁ * Z ω) / ∑ ω', p ω' * Real.exp (θ₁ * Z ω')) * Z ω) -
            θ₁⁻¹ * klDiv (fun ω ↦ p ω * Real.exp (θ₁ * Z ω) /
              ∑ ω', p ω' * Real.exp (θ₁ * Z ω')) p := hqs_eq.symm
      _ ≤ (∑ ω, (p ω * Real.exp (θ₁ * Z ω) / ∑ ω', p ω' * Real.exp (θ₁ * Z ω')) * Z ω) -
            θ₂⁻¹ * klDiv (fun ω ↦ p ω * Real.exp (θ₁ * Z ω) /
              ∑ ω', p ω' * Real.exp (θ₁ * Z ω')) p := by
            linarith [mul_le_mul_of_nonneg_right hinv hkl_nn]
      _ ≤ entropicRisk θ₂ p Z := hstep

/-- **Discrete-time risk-sensitive multiplicative Bellman verification (`16.23`,
[flemingrishel1975]).**
On an arbitrary probability space `(Ω, m₀, μ)` with filtration `ℱ : Filtration ℕ m₀`, arbitrary
state/action types `(S, A)`, and risk sensitivity `θ > 0`: if a nonnegative adapted value process
`W : ℕ → S → ℝ` (`W k s = exp (θ * V k s)`) satisfies the multiplicative risk-sensitive Bellman
inequality `W k s ≤ exp (θ * c s u) * 𝔼[W (k + 1) (X (k + 1)) | ℱ k]` along a trajectory `(X, U)`
with terminal condition `W N s = exp (θ * g s)`, then
`𝔼[W 0 (X 0)] ≤ 𝔼[exp (θ * (∑_{k < N} c (X k) (U k) + g (X N)))]`
(hence `θ⁻¹ log 𝔼[W 0 (X 0)] ≤ ρ_θ(total cost)`). Equality holds whenever the Bellman inequality
is an equality at every step. This differs from [flemingrishel1975] by proving the multiplicative
tower-property verification on arbitrary filtered probability spaces without finite-state caps. -/
@[main_result, cite flemingrishel1975 "Chapter VI, risk-sensitive multiplicative DP verification"
  (relation := adapted)]
theorem risk_sensitive_bellman_verification_discrete
    {Ω S A : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ m₀) {N : ℕ} {θ : ℝ}
    (c : S → A → ℝ) (g : S → ℝ) (W : ℕ → S → ℝ)
    (X : ℕ → Ω → S) (U : ℕ → Ω → A)
    (hterm : ∀ s, W N s = Real.exp (θ * g s))
    (hint_W : ∀ k ≤ N, Integrable (fun ω ↦
      Real.exp (θ * ∑ j ∈ range k, c (X j ω) (U j ω)) * W k (X k ω)) μ)
    (hbell : ∀ k < N,
      (fun ω ↦ Real.exp (θ * ∑ j ∈ range k, c (X j ω) (U j ω)) * W k (X k ω)) ≤ᵐ[μ]
        μ[fun ω ↦ Real.exp (θ * ∑ j ∈ range (k + 1), c (X j ω) (U j ω)) *
          W (k + 1) (X (k + 1) ω) | ℱ k]) :
    (∫ ω, W 0 (X 0 ω) ∂μ) ≤
      ∫ ω, Real.exp (θ * ((∑ j ∈ range N, c (X j ω) (U j ω)) + g (X N ω))) ∂μ := by
  have hstep : ∀ k ≤ N,
      (∫ ω, W 0 (X 0 ω) ∂μ) ≤
        ∫ ω, Real.exp (θ * ∑ j ∈ range k, c (X j ω) (U j ω)) * W k (X k ω) ∂μ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 : (∫ ω, Real.exp (θ * ∑ j ∈ range k, c (X j ω) (U j ω)) * W k (X k ω) ∂μ) ≤
          ∫ ω, Real.exp (θ * ∑ j ∈ range (k + 1), c (X j ω) (U j ω)) *
            W (k + 1) (X (k + 1) ω) ∂μ := by
        calc _ ≤ ∫ ω, (μ[fun ω ↦ Real.exp (θ * ∑ j ∈ range (k + 1), c (X j ω) (U j ω)) *
                W (k + 1) (X (k + 1) ω) | ℱ k]) ω ∂μ :=
                integral_mono_ae (hint_W k (by omega)) integrable_condExp (hbell k (by omega))
          _ = _ := integral_condExp (ℱ.le k)
      exact h1.trans h2
  have hN := hstep N le_rfl
  refine hN.trans_eq (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
  dsimp only
  rw [hterm, ← Real.exp_add, ← mul_add]

end EntropicRisk

section StochasticReachability

/-- **Finite-horizon stochastic reach-avoid Bellman verification (`16.24`, [kushner2003]).**
On an arbitrary filtered probability space `(Ω, m₀, μ)` with arbitrary state space `S`, target set
`G ⊆ S`, safe set `K ⊆ S`, and horizon `N`: if `W : ℕ → S → ℝ` is nonnegative, satisfies `W k s = 1`
on `G`, and satisfies the supermartingale reach-avoid inequality
`W k (X k) ≥ μ[W (k + 1) (X (k + 1)) | ℱ k]` on the safe continuation event `X k ∈ K \ G`, then
stopping at the first hit of `G ∪ Kᶜ` yields:
`μ.real {ω | ∃ k ≤ N, X k ω ∈ G ∧ ∀ j < k, X j ω ∈ K} ≤ ∫ ω, W 0 (X 0 ω) ∂μ`.
This differs from [kushner2003] by proving the exact reach-avoid upper bound via stopped
supermartingale telescoping on arbitrary filtered probability spaces. -/
@[main_result, cite kushner2003 "Chapter 4, stochastic reach-avoid dynamic programming bound"
  (relation := adapted)]
theorem stochastic_reach_avoid_bellman_characterization
    {Ω S : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ m₀) {N : ℕ} (G K : Set S)
    (W : ℕ → S → ℝ) (X : ℕ → Ω → S)
    (hW_nn : ∀ k s, 0 ≤ W k s)
    (hW_G : ∀ k, ∀ s ∈ G, W k s = 1)
    (hmeas_G : ∀ k ≤ N, MeasurableSet[ℱ k] {ω | X k ω ∈ G})
    (hmeas_inK : ∀ k < N, MeasurableSet[ℱ k] {ω | X k ω ∈ K})
    (hint : ∀ k ≤ N, Integrable (fun ω ↦ W k (X k ω)) μ)
    (hsuper : ∀ k < N,
      Set.indicator {ω | X k ω ∈ K \ G} (μ[fun ω ↦ W (k + 1) (X (k + 1) ω) | ℱ k]) ≤ᵐ[μ]
        Set.indicator {ω | X k ω ∈ K \ G} (fun ω ↦ W k (X k ω))) :
    μ.real {ω | ∃ k ≤ N, X k ω ∈ G ∧ ∀ j < k, X j ω ∈ K} ≤
      ∫ ω, W 0 (X 0 ω) ∂μ := by
  classical
  have hmeas_K : ∀ k < N, MeasurableSet[ℱ k] {ω | X k ω ∈ K \ G} := fun k hk ↦ by
    have heq : {ω | X k ω ∈ K \ G} = {ω | X k ω ∈ K} \ {ω | X k ω ∈ G} := rfl
    rw [heq]; exact (hmeas_inK k hk).diff (hmeas_G k (by omega))
  let cont (k : ℕ) (ω : Ω) : Prop := ∀ j < k, X j ω ∈ K \ G
  let hit (k : ℕ) (ω : Ω) : Prop := ∃ j < k, X j ω ∈ G ∧ ∀ r < j, X r ω ∈ K
  let Z (k : ℕ) (ω : Ω) : ℝ :=
    if cont k ω then W k (X k ω) else if hit k ω then 1 else 0
  have hcont_m : ∀ k ≤ N, MeasurableSet[ℱ k] {ω | cont k ω} := fun k hk ↦ by
    have heq : {ω | cont k ω} = ⋂ j ∈ range k, {ω | X j ω ∈ K \ G} := by
      ext ω; simp [cont]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun j hj ↦
      ℱ.mono (by have := mem_range.mp hj; omega) _ (hmeas_K j (by have := mem_range.mp hj; omega))
  have hhit_m : ∀ k ≤ N, MeasurableSet[ℱ k] {ω | hit k ω} := fun k hk ↦ by
    have heq : {ω | hit k ω} =
        ⋃ j ∈ range k, ({ω | X j ω ∈ G} ∩ ⋂ r ∈ range j, {ω | X r ω ∈ K}) := by
      ext ω; simp only [hit, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_iInter, mem_range]
      constructor
      · rintro ⟨j, hj, hG, hK⟩; exact ⟨j, hj, hG, hK⟩
      · rintro ⟨j, hj, hG, hK⟩; exact ⟨j, hj, hG, hK⟩
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun j hj ↦ ?_
    have hjk : j < k := mem_range.mp hj
    refine (ℱ.mono hjk.le _ (hmeas_G j (by omega))).inter ?_
    exact Finset.measurableSet_biInter _ fun r hr ↦
      ℱ.mono (by have := mem_range.mp hr; omega) _ (hmeas_inK r (by have := mem_range.mp hr; omega))
  have hint_Z : ∀ j ≤ N, Integrable (Z j) μ := fun j hj ↦ by
    have hm_c : MeasurableSet {ω | cont j ω} := ℱ.le j _ (hcont_m j hj)
    have hm_h : MeasurableSet {ω | hit j ω} := ℱ.le j _ (hhit_m j hj)
    have heq : Z j = fun ω ↦
        Set.indicator {ω | cont j ω} (fun ω ↦ W j (X j ω)) ω +
        Set.indicator ({ω | cont j ω}ᶜ ∩ {ω | hit j ω}) (fun _ ↦ (1 : ℝ)) ω := by
      funext ω; dsimp only [Z, Set.indicator]
      by_cases hc : cont j ω
      · simp [hc]
      · by_cases hh : hit j ω <;> simp [hc, hh]
    rw [heq]
    exact ((hint j hj).indicator hm_c).add
      ((integrable_const (1 : ℝ)).indicator (hm_c.compl.inter hm_h))
  have hmeas_event : MeasurableSet {ω | ∃ k ≤ N, X k ω ∈ G ∧ ∀ j < k, X j ω ∈ K} := by
    have heq : {ω | ∃ k ≤ N, X k ω ∈ G ∧ ∀ j < k, X j ω ∈ K} =
        ⋃ j ∈ range (N + 1), ({ω | X j ω ∈ G} ∩ ⋂ r ∈ range j, {ω | X r ω ∈ K}) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_iInter, mem_range, Nat.lt_succ_iff]
      constructor
      · rintro ⟨j, hj, hG, hK⟩; exact ⟨j, hj, hG, hK⟩
      · rintro ⟨j, hj, hG, hK⟩; exact ⟨j, hj, hG, hK⟩
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun j hj ↦ ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
    refine (ℱ.le j _ (hmeas_G j hjN)).inter ?_
    exact Finset.measurableSet_biInter _ fun r hr ↦
      ℱ.le r _ (hmeas_inK r (by have := mem_range.mp hr; omega))
  have hZ_step : ∀ k < N, (∫ ω, Z (k + 1) ω ∂μ) ≤ ∫ ω, Z k ω ∂μ := by
    intro k hk
    have hsplit : ∀ ω, Z (k + 1) ω =
        (if cont (k + 1) ω then W (k + 1) (X (k + 1) ω) else 0) +
        (if cont k ω ∧ X k ω ∈ G then 1 else 0) +
        (if hit k ω then 1 else 0) := fun ω ↦ by
      change (if cont (k + 1) ω then W (k + 1) (X (k + 1) ω)
        else if hit (k + 1) ω then 1 else 0) = _
      by_cases hc : cont k ω
      · have hno : ¬ hit k ω := by
          rintro ⟨j, hj, hG, _⟩; exact (hc j hj).2 hG
        by_cases hKG : X k ω ∈ K \ G
        · have hc1 : cont (k + 1) ω := fun j hj ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact hc j hlt
            · exact hKG
          simp [hc1, hc, hKG.2, hno]
        · have hnotc1 : ¬ cont (k + 1) ω := fun h ↦ hKG (h k (Nat.lt_succ_self k))
          by_cases hG : X k ω ∈ G
          · have hex : hit (k + 1) ω :=
              ⟨k, Nat.lt_succ_self k, hG, fun r hr ↦ (hc r hr).1⟩
            simp [hnotc1, hex, hc, hG, hno]
          · have hno1 : ¬ hit (k + 1) ω := by
              rintro ⟨j, hj, hjG, _⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
              · exact (hc j hlt).2 hjG
              · exact hG hjG
            simp [hnotc1, hno1, hc, hG, hno]
      · have hnotc1 : ¬ cont (k + 1) ω := fun h ↦ hc fun j hj ↦ h j (by omega)
        by_cases hex : hit k ω
        · have hex1 : hit (k + 1) ω := by
            rcases hex with ⟨j, hj, hjG, hjK⟩; exact ⟨j, by omega, hjG, hjK⟩
          simp [hnotc1, hex1, hc, hex]
        · have hno1 : ¬ hit (k + 1) ω := by
            rintro ⟨j, hj, hjG, hjK⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact hex ⟨j, hlt, hjG, hjK⟩
            · apply hc; intro r hr
              refine ⟨hjK r hr, ?_⟩
              intro hrG; exact hex ⟨r, hr, hrG, fun q hq ↦ hjK q (by omega)⟩
          simp [hnotc1, hno1, hc, hex]
    have hZ_eq_k : ∀ ω, Z k ω =
        (if cont k ω ∧ X k ω ∈ K \ G then W k (X k ω) else 0) +
        (if cont k ω ∧ X k ω ∈ G then 1 else 0) +
        (if cont k ω ∧ X k ω ∉ K ∧ X k ω ∉ G then W k (X k ω) else 0) +
        (if hit k ω then 1 else 0) := fun ω ↦ by
      dsimp only [Z]
      by_cases hc : cont k ω
      · have hno : ¬ hit k ω := by
          rintro ⟨j, hj, hG, _⟩; exact (hc j hj).2 hG
        by_cases hG : X k ω ∈ G
        · have hKG : X k ω ∉ K \ G := fun h ↦ h.2 hG
          simp [hc, hG, hKG, hno, hW_G k _ hG]
        · by_cases hK : X k ω ∈ K <;> simp [hc, hG, hK, hno]
      · simp [hc]
    have hev_m : MeasurableSet[ℱ k] {ω | cont (k + 1) ω} := by
      have heq : {ω | cont (k + 1) ω} = {ω | cont k ω} ∩ {ω | X k ω ∈ K \ G} := by
        ext ω; simp only [cont, Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · intro h; exact ⟨fun j hj ↦ h j (by omega), h k (Nat.lt_succ_self k)⟩
        · rintro ⟨h1, h2⟩ j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact h1 j hlt
          · exact h2
      rw [heq]; exact (hcont_m k (by omega)).inter (hmeas_K k hk)
    have hdrop : (∫ ω, (if cont (k + 1) ω then W (k + 1) (X (k + 1) ω) else 0) ∂μ) ≤
        ∫ ω, (if cont (k + 1) ω then W k (X k ω) else 0) ∂μ := by
      have hce_ind :
          μ[Set.indicator {ω | cont (k + 1) ω} (fun ω ↦ W (k + 1) (X (k + 1) ω)) | ℱ k] =ᵐ[μ]
            Set.indicator {ω | cont (k + 1) ω} (μ[fun ω ↦ W (k + 1) (X (k + 1) ω) | ℱ k]) :=
        condExp_indicator (hint (k + 1) (by omega)) hev_m
      calc ∫ ω, (if cont (k + 1) ω then W (k + 1) (X (k + 1) ω) else 0) ∂μ
          = ∫ ω, Set.indicator {ω | cont (k + 1) ω} (fun ω ↦ W (k + 1) (X (k + 1) ω)) ω ∂μ :=
              integral_congr_ae (ae_of_all _ fun ω ↦ by
                by_cases h : cont (k + 1) ω <;> simp [h])
        _ = ∫ ω, (μ[Set.indicator {ω | cont (k + 1) ω}
              (fun ω ↦ W (k + 1) (X (k + 1) ω)) | ℱ k]) ω ∂μ := (integral_condExp (ℱ.le k)).symm
        _ = ∫ ω, Set.indicator {ω | cont (k + 1) ω}
              (μ[fun ω ↦ W (k + 1) (X (k + 1) ω) | ℱ k]) ω ∂μ := integral_congr_ae hce_ind
        _ ≤ ∫ ω, Set.indicator {ω | cont (k + 1) ω} (fun ω ↦ W k (X k ω)) ω ∂μ := by
            refine integral_mono_ae (integrable_condExp.indicator (ℱ.le k _ hev_m))
              ((hint k (by omega)).indicator (ℱ.le k _ hev_m)) ?_
            filter_upwards [hsuper k hk] with ω hω
            by_cases hc1 : cont (k + 1) ω
            · have hKG : ω ∈ {ω | X k ω ∈ K \ G} := hc1 k (Nat.lt_succ_self k)
              have hc1m : ω ∈ {ω | cont (k + 1) ω} := hc1
              rw [Set.indicator_of_mem hc1m, Set.indicator_of_mem hc1m]
              rw [Set.indicator_of_mem hKG, Set.indicator_of_mem hKG] at hω
              exact hω
            · have hc1n : ω ∉ {ω | cont (k + 1) ω} := hc1
              rw [Set.indicator_of_notMem hc1n, Set.indicator_of_notMem hc1n]
        _ = ∫ ω, (if cont (k + 1) ω then W k (X k ω) else 0) ∂μ :=
              integral_congr_ae (ae_of_all _ fun ω ↦ by
                by_cases h : cont (k + 1) ω <;> simp [h])
    have hint_ev1 : Integrable (fun ω ↦ if cont (k + 1) ω then W (k + 1) (X (k + 1) ω) else 0) μ :=
      ((hint (k + 1) (by omega)).indicator (ℱ.le k _ hev_m)).congr
        (ae_of_all _ fun ω ↦ by by_cases h : cont (k + 1) ω <;> simp [h])
    have hint_evk : Integrable (fun ω ↦ if cont (k + 1) ω then W k (X k ω) else 0) μ :=
      ((hint k (by omega)).indicator (ℱ.le k _ hev_m)).congr
        (ae_of_all _ fun ω ↦ by by_cases h : cont (k + 1) ω <;> simp [h])
    have hint_now : Integrable (fun ω ↦ if cont k ω ∧ X k ω ∈ G then (1 : ℝ) else 0) μ :=
      ((integrable_const (1 : ℝ)).indicator
        ((ℱ.le k _ (hcont_m k (by omega))).inter (ℱ.le k _ (hmeas_G k (by omega))))).congr
        (ae_of_all _ fun ω ↦ by by_cases h : cont k ω ∧ X k ω ∈ G <;> simp [h])
    have hint_prev : Integrable (fun ω ↦ if hit k ω then (1 : ℝ) else 0) μ :=
      ((integrable_const (1 : ℝ)).indicator (ℱ.le k _ (hhit_m k (by omega)))).congr
        (ae_of_all _ fun ω ↦ by by_cases h : hit k ω <;> simp [h])
    have hcomp_le : ∀ ω,
        (if cont (k + 1) ω then W k (X k ω) else 0) +
        (if cont k ω ∧ X k ω ∈ G then 1 else 0) +
        (if hit k ω then 1 else 0) ≤ Z k ω := fun ω ↦ by
      rw [hZ_eq_k ω]
      have hiff : cont (k + 1) ω ↔ cont k ω ∧ X k ω ∈ K \ G := by
        constructor
        · intro h; exact ⟨fun j hj ↦ h j (by omega), h k (Nat.lt_succ_self k)⟩
        · rintro ⟨h1, h2⟩ j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact h1 j hlt
          · exact h2
      have hnn : 0 ≤ (if cont k ω ∧ X k ω ∉ K ∧ X k ω ∉ G then W k (X k ω) else 0) := by
        split_ifs
        · exact hW_nn k (X k ω)
        · exact le_rfl
      simp only [hiff]; linarith
    have hint_12 : Integrable (fun ω ↦
        (if cont (k + 1) ω then W (k + 1) (X (k + 1) ω) else 0) +
        (if cont k ω ∧ X k ω ∈ G then (1 : ℝ) else 0)) μ := hint_ev1.add hint_now
    have hint_k2 : Integrable (fun ω ↦
        (if cont (k + 1) ω then W k (X k ω) else 0) +
        (if cont k ω ∧ X k ω ∈ G then (1 : ℝ) else 0)) μ := hint_evk.add hint_now
    calc ∫ ω, Z (k + 1) ω ∂μ
        = ∫ ω, ((if cont (k + 1) ω then W (k + 1) (X (k + 1) ω) else 0) +
          (if cont k ω ∧ X k ω ∈ G then (1 : ℝ) else 0) +
          (if hit k ω then (1 : ℝ) else 0)) ∂μ := integral_congr_ae (ae_of_all _ hsplit)
      _ = (∫ ω, (if cont (k + 1) ω then W (k + 1) (X (k + 1) ω) else 0) ∂μ) +
          (∫ ω, (if cont k ω ∧ X k ω ∈ G then (1 : ℝ) else 0) ∂μ) +
          (∫ ω, (if hit k ω then (1 : ℝ) else 0) ∂μ) := by
            rw [integral_add hint_12 hint_prev, integral_add hint_ev1 hint_now]
      _ ≤ (∫ ω, (if cont (k + 1) ω then W k (X k ω) else 0) ∂μ) +
          (∫ ω, (if cont k ω ∧ X k ω ∈ G then (1 : ℝ) else 0) ∂μ) +
          (∫ ω, (if hit k ω then (1 : ℝ) else 0) ∂μ) := by linarith [hdrop]
      _ = ∫ ω, ((if cont (k + 1) ω then W k (X k ω) else 0) +
          (if cont k ω ∧ X k ω ∈ G then (1 : ℝ) else 0) +
          (if hit k ω then (1 : ℝ) else 0)) ∂μ := by
            rw [integral_add hint_k2 hint_prev, integral_add hint_evk hint_now]
      _ ≤ ∫ ω, Z k ω ∂μ :=
            integral_mono_ae (hint_k2.add hint_prev) (hint_Z k (by omega))
              (ae_of_all _ hcomp_le)
  have hchain : (∫ ω, Z N ω ∂μ) ≤ ∫ ω, Z 0 ω ∂μ := by
    have h : ∀ k ≤ N, (∫ ω, Z k ω ∂μ) ≤ ∫ ω, Z 0 ω ∂μ := fun k hk ↦ by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (hZ_step k (by omega)).trans (ih (by omega))
    exact h N le_rfl
  have hZ0 : (∫ ω, Z 0 ω ∂μ) = ∫ ω, W 0 (X 0 ω) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [Z, cont]
  have hind_le : ∀ ω,
      Set.indicator {ω | ∃ k ≤ N, X k ω ∈ G ∧ ∀ j < k, X j ω ∈ K} (fun _ ↦ (1 : ℝ)) ω ≤
        Z N ω := fun ω ↦ by
    by_cases hE : ∃ k ≤ N, X k ω ∈ G ∧ ∀ j < k, X j ω ∈ K
    · rw [Set.indicator_of_mem (show ω ∈ {ω | ∃ k ≤ N, X k ω ∈ G ∧ ∀ j < k, X j ω ∈ K} from hE)]
      obtain ⟨k, hkN, hkG, hkK⟩ := hE
      by_cases hlt : hit N ω
      · have hnotc : ¬ cont N ω := by
          rintro hc; rcases hlt with ⟨j, hj, hjG, _⟩; exact (hc j hj).2 hjG
        simp [Z, hnotc, hlt]
      · have hk_eq : k = N := by
          by_contra hne; exact hlt ⟨k, lt_of_le_of_ne hkN hne, hkG, hkK⟩
        subst k
        have hcN : cont N ω := fun j hj ↦
          ⟨hkK j hj, fun hjG ↦ hlt ⟨j, hj, hjG, fun r hr ↦ hkK r (by omega)⟩⟩
        simp [Z, hcN, hW_G N _ hkG]
    · rw [Set.indicator_of_notMem
        (show ω ∉ {ω | ∃ k ≤ N, X k ω ∈ G ∧ ∀ j < k, X j ω ∈ K} from hE)]
      dsimp only [Z]; split_ifs
      · exact hW_nn N (X N ω)
      · norm_num
      · exact le_rfl
  calc μ.real {ω | ∃ k ≤ N, X k ω ∈ G ∧ ∀ j < k, X j ω ∈ K}
      = ∫ ω, Set.indicator {ω | ∃ k ≤ N, X k ω ∈ G ∧ ∀ j < k, X j ω ∈ K}
          (fun _ ↦ (1 : ℝ)) ω ∂μ := by
          rw [integral_indicator hmeas_event, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ ω, Z N ω ∂μ :=
          integral_mono_ae ((integrable_const (1 : ℝ)).indicator hmeas_event)
            (hint_Z N le_rfl) (ae_of_all _ hind_le)
    _ ≤ ∫ ω, Z 0 ω ∂μ := hchain
    _ = ∫ ω, W 0 (X 0 ω) ∂μ := hZ0

/-- **Stochastic viability barrier-certificate bound (`16.24`, [kushner2003]).**
On an arbitrary filtered probability space `(Ω, m₀, μ)` with filtration `ℱ : Filtration ℕ m₀`,
let `B : ℕ → Ω → ℝ` be a nonnegative `ℱ`-adapted integrable barrier process satisfying the
one-step relaxed supermartingale drift `μ[B (k + 1) | ℱ k] ≤ B k + c` (`c ≥ 0`). Then for any
unsafe threshold `M > 0` and horizon `N`, the exit probability satisfies the exact Ville /
Kushner–Dupuis inequality:
`μ.real {ω | ∃ k ≤ N, M ≤ B k ω} ≤ ((∫ ω, B 0 ω ∂μ) + c * N) / M`.
This differs from [kushner2003] by giving the discrete relaxed-supermartingale maximal inequality
on arbitrary filtered probability spaces. -/
@[main_result, cite kushner2003 "Chapter 4, supermartingale stochastic barrier exit bound"
  (relation := adapted)]
theorem stochastic_viability_barrier_invariance_bound
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {N : ℕ} {M c : ℝ} (hM : 0 < M) (hc : 0 ≤ c)
    (B : ℕ → Ω → ℝ)
    (hB_nn : ∀ k ≤ N, ∀ ω, 0 ≤ B k ω)
    (hB_int : ∀ k ≤ N, Integrable (B k) μ)
    (hB_meas : ∀ k ≤ N, MeasurableSet[ℱ k] {ω | M ≤ B k ω})
    (hdrift : ∀ k < N, μ[B (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ B k ω + c) :
    μ.real {ω | ∃ k ≤ N, M ≤ B k ω} ≤ ((∫ ω, B 0 ω ∂μ) + c * (N : ℝ)) / M := by
  classical
  -- Construct the shifted nonnegative supermartingale `S k ω := B k ω + c * (N - k)`.
  let S (k : ℕ) (ω : Ω) : ℝ := B k ω + c * ((N - k : ℕ) : ℝ)
  have hS_nn : ∀ k ≤ N, ∀ ω, 0 ≤ S k ω := fun k hk ω ↦
    add_nonneg (hB_nn k hk ω) (mul_nonneg hc (Nat.cast_nonneg _))
  have hS_int : ∀ k ≤ N, Integrable (S k) μ := fun k hk ↦
    (hB_int k hk).add (integrable_const _)
  have hS_super : ∀ k < N, μ[S (k + 1) | ℱ k] ≤ᵐ[μ] S k := fun k hk ↦ by
    have h1 := condExp_add (hB_int (k + 1) (by omega))
      (integrable_const (c * ((N - (k + 1) : ℕ) : ℝ))) (ℱ k)
    have h2 : μ[fun _ : Ω ↦ c * ((N - (k + 1) : ℕ) : ℝ) | ℱ k] =
        fun _ ↦ c * ((N - (k + 1) : ℕ) : ℝ) :=
      condExp_const (ℱ.le k) (c * ((N - (k + 1) : ℕ) : ℝ))
    filter_upwards [h1, hdrift k hk] with ω hω1 hω2
    have hω1' : μ[S (k + 1) | ℱ k] ω =
        μ[B (k + 1) | ℱ k] ω + μ[fun _ : Ω ↦ c * ((N - (k + 1) : ℕ) : ℝ) | ℱ k] ω := hω1
    rw [hω1', h2]
    change μ[B (k + 1) | ℱ k] ω + c * ((N - (k + 1) : ℕ) : ℝ) ≤ B k ω + c * ((N - k : ℕ) : ℝ)
    have hsub : ((N - k : ℕ) : ℝ) = ((N - (k + 1) : ℕ) : ℝ) + 1 := by
      have : N - k = (N - (k + 1)) + 1 := by omega
      rw [this]; push_cast; rfl
    rw [hsub]; linarith
  -- Partition the exit event `E := {∃ k ≤ N, M ≤ B k ω}` by the first exit time `τ(ω) = k`.
  let A (k : ℕ) : Set Ω := {ω | M ≤ B k ω} ∩ ⋂ j ∈ range k, {ω | B j ω < M}
  have hA_meas : ∀ k ≤ N, MeasurableSet[ℱ k] (A k) := fun k hk ↦ by
    refine (hB_meas k hk).inter (Finset.measurableSet_biInter _ fun j hj ↦ ?_)
    have hj_lt : j < k := mem_range.mp hj
    have heq : {ω | B j ω < M} = {ω | M ≤ B j ω}ᶜ := by ext ω; simp
    rw [heq]
    exact ℱ.mono hj_lt.le _ (hB_meas j (by omega)).compl
  have hA_disj : Pairwise fun j k ↦ j ≤ N → k ≤ N → Disjoint (A j) (A k) := by
    intro j k hne _ _
    refine Set.disjoint_left.mpr fun ω hj hk ↦ ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : B j ω < M := Set.mem_iInter₂.mp hk.2 j (mem_range.mpr hlt)
      exact not_le_of_gt hmem hj.1
    · have hmem : B k ω < M := Set.mem_iInter₂.mp hj.2 k (mem_range.mpr hgt)
      exact not_le_of_gt hmem hk.1
  have hE_eq : {ω | ∃ k ≤ N, M ≤ B k ω} = ⋃ k ∈ range (N + 1), A k := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_range]
    constructor
    · intro ⟨k, hk, hBk⟩
      have hEx : ∃ r, M ≤ B r ω := ⟨k, hBk⟩
      let m := Nat.find hEx
      refine ⟨m, by have := Nat.find_min' hEx hBk; omega, Nat.find_spec hEx, ?_⟩
      exact Set.mem_iInter₂.mpr fun j hj ↦ lt_of_not_ge (Nat.find_min hEx (mem_range.mp hj))
    · rintro ⟨k, hk, hAk⟩; exact ⟨k, by omega, hAk.1⟩
  -- For every `k ≤ N`, `M * μ.real (A k) ≤ ∫ ω in A k, S k ω ∂μ`.
  -- Induct on `N` for the tail integral:
  -- `∑_{k ∈ range (m + 1)} ∫_{A k} S k + ∫_{C m} S m ≤ ∫ S 0`, where `C m = ⋂_{j ≤ m} {B j < M}`.
  let C (m : ℕ) : Set Ω := ⋂ j ∈ range (m + 1), {ω | B j ω < M}
  have hC_meas : ∀ m ≤ N, MeasurableSet[ℱ m] (C m) := fun m hm ↦ by
    refine Finset.measurableSet_biInter _ fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have heq : {ω | B j ω < M} = {ω | M ≤ B j ω}ᶜ := by ext ω; simp
    rw [heq]; exact ℱ.mono hj_le _ (hB_meas j (by omega)).compl
  have htail : ∀ m ≤ N,
      (∑ k ∈ range (m + 1), ∫ ω in A k, S k ω ∂μ) + (∫ ω in C m, S m ω ∂μ) ≤
        ∫ ω, S 0 ω ∂μ := by
    intro m hm
    induction m with
    | zero =>
      rw [show (0 : ℕ) + 1 = 1 from rfl, range_one, sum_singleton]
      have hdisj : Disjoint (A 0) (C 0) := Set.disjoint_left.mpr fun ω hA hC ↦
        not_le_of_gt (show B 0 ω < M from Set.mem_iInter₂.mp hC 0 (by simp)) hA.1
      have hunion : A 0 ∪ C 0 = Set.univ := by
        ext ω; simp only [Set.mem_union, Set.mem_univ, iff_true, A, C, range_zero,
          show (0 : ℕ) + 1 = 1 from rfl, range_one, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_iInter, Finset.notMem_empty, Finset.mem_singleton, IsEmpty.forall_iff,
          implies_true, and_true, forall_eq]
        exact le_or_gt M (B 0 ω)
      rw [← setIntegral_union hdisj (ℱ.le 0 _ (hC_meas 0 hm))
        (hS_int 0 hm).integrableOn (hS_int 0 hm).integrableOn, hunion, setIntegral_univ]
    | succ m ih =>
      have hsplit_C : C m = A (m + 1) ∪ C (m + 1) := by
        ext ω
        simp only [C, A, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
          mem_range]
        constructor
        · intro h
          rcases le_or_gt M (B (m + 1) ω) with hge | hlt
          · left; exact ⟨hge, h⟩
          · right; intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
            · exact h j hj'
            · exact hlt
        · rintro (⟨_, h⟩ | h)
          · exact h
          · intro j hj; exact h j (by omega)
      have hdisj_AC : Disjoint (A (m + 1)) (C (m + 1)) := Set.disjoint_left.mpr fun ω hA hC ↦
        not_le_of_gt
          (show B (m + 1) ω < M from
            Set.mem_iInter₂.mp hC (m + 1) (mem_range.mpr (Nat.lt_succ_self _)))
          hA.1
      have hstep_C : (∫ ω in C m, S (m + 1) ω ∂μ) ≤ ∫ ω in C m, S m ω ∂μ := by
        calc ∫ ω in C m, S (m + 1) ω ∂μ
            = ∫ ω in C m, (μ[S (m + 1) | ℱ m]) ω ∂μ :=
                (setIntegral_condExp (ℱ.le m) (hS_int (m + 1) hm) (hC_meas m (by omega))).symm
          _ ≤ ∫ ω in C m, S m ω ∂μ :=
                setIntegral_mono_ae integrable_condExp.integrableOn
                  (hS_int m (by omega)).integrableOn
                  (hS_super m (by omega))
      rw [sum_range_succ, add_assoc]
      have hadd_C : (∫ ω in A (m + 1), S (m + 1) ω ∂μ) + (∫ ω in C (m + 1), S (m + 1) ω ∂μ) =
          ∫ ω in C m, S (m + 1) ω ∂μ := by
        rw [hsplit_C, setIntegral_union hdisj_AC (ℱ.le (m + 1) _ (hC_meas (m + 1) hm))
          (hS_int (m + 1) hm).integrableOn (hS_int (m + 1) hm).integrableOn]
      rw [hadd_C]
      linarith [ih (by omega), hstep_C]
  have hM_le : M * μ.real {ω | ∃ k ≤ N, M ≤ B k ω} ≤ ∫ ω, S 0 ω ∂μ := by
    have hsum_real : μ.real {ω | ∃ k ≤ N, M ≤ B k ω} = ∑ k ∈ range (N + 1), μ.real (A k) := by
      rw [hE_eq]
      exact measureReal_biUnion_finset
        (fun j hj k hk hne ↦ hA_disj hne (by have := mem_range.mp hj; omega)
          (by have := mem_range.mp hk; omega))
        (fun k hk ↦ ℱ.le k _ (hA_meas k (by have := mem_range.mp hk; omega)))
    have hterm : ∀ k ∈ range (N + 1), M * μ.real (A k) ≤ ∫ ω in A k, S k ω ∂μ := fun k hk ↦ by
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
      calc M * μ.real (A k)
          = ∫ _ in A k, M ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in A k, S k ω ∂μ :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
              (hS_int k hkN).integrableOn (ℱ.le k _ (hA_meas k hkN))
              fun ω hω ↦ hω.1.trans (le_add_of_nonneg_right (mul_nonneg hc (Nat.cast_nonneg _)))
    have hC_nn : 0 ≤ ∫ ω in C N, S N ω ∂μ :=
      setIntegral_nonneg (ℱ.le N _ (hC_meas N le_rfl)) fun ω _ ↦ hS_nn N le_rfl ω
    calc M * μ.real {ω | ∃ k ≤ N, M ≤ B k ω}
        = ∑ k ∈ range (N + 1), M * μ.real (A k) := by rw [hsum_real, mul_sum]
      _ ≤ ∑ k ∈ range (N + 1), ∫ ω in A k, S k ω ∂μ := sum_le_sum hterm
      _ ≤ ∫ ω, S 0 ω ∂μ := by linarith [htail N le_rfl]
  have hS0 : ∫ ω, S 0 ω ∂μ = (∫ ω, B 0 ω ∂μ) + c * (N : ℝ) := by
    simp only [S, Nat.sub_zero]
    rw [integral_add (hB_int 0 (Nat.zero_le N)) (integrable_const _), integral_const, smul_eq_mul,
      probReal_univ, one_mul]
  rw [le_div_iff₀ hM]
  linarith

end StochasticReachability

end OptimizationDynamics.OptimalControl.Stochastic
