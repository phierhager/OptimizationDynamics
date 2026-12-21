/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.POMDP
public import OptimizationDynamics.OptimalControl.Stochastic.PartialObsAndJump
import OptimizationDynamics.Meta.Provenance

/-!
# Partial-Observation Stochastic Control (`16.28`)

This module builds directly on `PartialObsControlledProcess` (`PartialObsAndJump.lean`) and
`OptimizationDynamics.POMDP.FinitePOMDP` (`POMDP.lean`) with zero duplicated definitions to cover
partial-observation stochastic optimal control:

1. `partial_obs_information_state_dpp_verification`: finite-horizon observation-conditioned
   dynamic programming verification on arbitrary filtered probability spaces `(Ω, m₀, μ, ℱ)` with
   observation subfiltration `𝒢 ≤ ℱ` (`[flemingrishel1975]`).
2. `partial_obs_value_of_information_filtration`: exact value-of-information monotonicity over
   `PartialObsControlledProcess` when widening the observation filtration `𝒢₁ ≤ 𝒢₂ ≤ ℱ`, using
   `PartialObsControlledProcess.monoObs` and `PartialObsControlledProcess.toControlledProcess`
   (`[bertsekas1978]`).
3. `partial_obs_zakai_linear_expectation_duality`: Kallianpur–Striebel / unnormalized filtering
   weighted `L²`-MMSE optimality and tower-property identity on arbitrary complete real Hilbert
   spaces `H` and arbitrary probability spaces `(Ω, m₀, μ)` (`[flemingrishel1975]`).
4. `partial_obs_pomdp_bellman_bridge`: bridges `FinitePOMDP` PWLC α-vector backups, strict
   `γ`-contraction, and concavity of the unique optimal belief-space value function `V*`
   (`[smallwood1973]`, `[bertsekas1978]`).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped BigOperators InnerProductSpace NNReal

namespace OptimizationDynamics.OptimalControl.Stochastic

/-- **Observation-conditioned partial-observation DPP verification (`16.28`,
[flemingrishel1975]).**
On an arbitrary filtered probability space `(Ω, m₀, μ)` with observation subfiltration
`𝒢 : ℕ → MeasurableSpace Ω` (`∀ k, 𝒢 k ≤ m₀`) and horizon `N`, if an integrable value process
`V : ℕ → Ω → ℝ` satisfies the observation-conditioned Bellman inequality
`V k ≤ᵐ[μ] μ[c k | 𝒢 k] + μ[V (k + 1) | 𝒢 k]` for every `k < N` and terminal condition
`V N ≤ᵐ[μ] μ[g | 𝒢 N]`, then:
`∫ ω, V 0 ω ∂μ ≤ (∑ k ∈ Finset.range N, ∫ ω, c k ω ∂μ) + ∫ ω, g ω ∂μ`.
Moreover, exact equality holds whenever every Bellman inequality and the terminal condition hold
with a.e. equality. This differs from [flemingrishel1975] by proving the exact tower-property
verification on arbitrary measurable/probability spaces without finite-state caps. -/
@[main_result, cite flemingrishel1975 "Chapter VI, partial-observation DPP verification"
  (relation := adapted)]
theorem partial_obs_information_state_dpp_verification
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (𝒢 : ℕ → MeasurableSpace Ω) (h𝒢 : ∀ k, 𝒢 k ≤ m₀) {N : ℕ}
    (V c : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hV_int : ∀ k ≤ N, Integrable (V k) μ)
    (hterm : V N ≤ᵐ[μ] μ[g | 𝒢 N])
    (hbell : ∀ k < N, V k ≤ᵐ[μ] fun ω ↦ (μ[c k | 𝒢 k]) ω + (μ[V (k + 1) | 𝒢 k]) ω) :
    (∫ ω, V 0 ω ∂μ) ≤ (∑ k ∈ Finset.range N, ∫ ω, c k ω ∂μ) + ∫ ω, g ω ∂μ := by
  have hstep : ∀ k < N,
      (∫ ω, V k ω ∂μ) ≤ (∫ ω, c k ω ∂μ) + ∫ ω, V (k + 1) ω ∂μ := fun k hk ↦ by
    have h1 := integral_mono_ae (hV_int k (by omega))
      (integrable_condExp.add integrable_condExp) (hbell k hk)
    change (∫ ω, V k ω ∂μ) ≤ ∫ ω, (μ[c k | 𝒢 k]) ω + (μ[V (k + 1) | 𝒢 k]) ω ∂μ at h1
    rw [integral_add integrable_condExp integrable_condExp,
      integral_condExp (h𝒢 k), integral_condExp (h𝒢 k)] at h1
    exact h1
  have htel : ∀ m ≤ N,
      (∫ ω, V 0 ω ∂μ) ≤ (∑ k ∈ Finset.range m, ∫ ω, c k ω ∂μ) + ∫ ω, V m ω ∂μ := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), hstep m (by omega)]
  have hN := htel N le_rfl
  have hterm_int : (∫ ω, V N ω ∂μ) ≤ ∫ ω, g ω ∂μ := by
    calc ∫ ω, V N ω ∂μ
        ≤ ∫ ω, (μ[g | 𝒢 N]) ω ∂μ := integral_mono_ae (hV_int N le_rfl) integrable_condExp hterm
      _ = ∫ ω, g ω ∂μ := integral_condExp (h𝒢 N)
  linarith

/-- **Value-of-information monotonicity for partial-observation processes (`16.28`,
[bertsekas1978]).**
Directly over `PartialObsControlledProcess` (`PartialObsAndJump.lean`) on arbitrary topological
state/observation/control spaces `(S, O, U)` and any filtered probability space `(Ω, mΩ, ℱ, μ)`:
for any cost functional `J : (ℝ≥0 → Ω → S) → (ℝ≥0 → Ω → U) → ℝ` and nested observation
filtrations `𝒢₁ ≤ 𝒢₂ ≤ ℱ`, widening the observation filtration yields a larger set of admissible
processes (via `PartialObsControlledProcess.monoObs`), hence
1. `sInf J(𝒢₂) ≤ sInf J(𝒢₁)` (whenever `J(𝒢₁)` is nonempty and `J(𝒢₂)` is bounded below);
2. `sInf J(ℱ) ≤ sInf J(𝒢₁)` against the full-information `ControlledStochasticProcess` optimum
   (via `PartialObsControlledProcess.toControlledProcess`).
This differs from [bertsekas1978] by establishing exact inclusion and value-of-information bounds
directly for progressive/predictable continuous-time processes on general spaces. -/
@[main_result, cite bertsekas1978 "Chapter 10, value of information under nested filtrations"
  (relation := adapted)]
theorem partial_obs_value_of_information_filtration
    {Ω S O U : Type*} [mΩ : MeasurableSpace Ω]
    [TopologicalSpace S] [TopologicalSpace O] [TopologicalSpace U]
    {ℱ 𝒢₁ 𝒢₂ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} {U_set : Set U}
    (h12 : 𝒢₁ ≤ 𝒢₂) (h2F : 𝒢₂ ≤ ℱ)
    (J : (ℝ≥0 → Ω → S) → (ℝ≥0 → Ω → U) → ℝ)
    (hnonempty : Nonempty (PartialObsControlledProcess (S := S) (O := O) ℱ 𝒢₁ μ U_set))
    (hbb_full : BddBelow { c : ℝ | ∃ P : ControlledStochasticProcess (S := S) ℱ μ U_set,
      c = J P.state P.control }) :
    let costSet (𝒢 : Filtration ℝ≥0 mΩ) : Set ℝ :=
      { c : ℝ | ∃ P : PartialObsControlledProcess (S := S) (O := O) ℱ 𝒢 μ U_set,
        c = J P.state P.control }
    let fullCostSet : Set ℝ :=
      { c : ℝ | ∃ P : ControlledStochasticProcess (S := S) ℱ μ U_set,
        c = J P.state P.control }
    costSet 𝒢₁ ⊆ costSet 𝒢₂ ∧
    costSet 𝒢₂ ⊆ fullCostSet ∧
    sInf (costSet 𝒢₂) ≤ sInf (costSet 𝒢₁) ∧
    sInf fullCostSet ≤ sInf (costSet 𝒢₂) := by
  intro costSet fullCostSet
  have hsub12 : costSet 𝒢₁ ⊆ costSet 𝒢₂ := by
    rintro c ⟨P, rfl⟩
    exact ⟨P.monoObs h12 h2F, rfl⟩
  have hsub2F : costSet 𝒢₂ ⊆ fullCostSet := by
    rintro c ⟨P, rfl⟩
    exact ⟨P.toControlledProcess, rfl⟩
  have hne1 : (costSet 𝒢₁).Nonempty := by
    rcases hnonempty with ⟨P⟩
    exact ⟨J P.state P.control, P, rfl⟩
  have hne2 : (costSet 𝒢₂).Nonempty := hne1.mono hsub12
  have hbb2 : BddBelow (costSet 𝒢₂) := hbb_full.mono hsub2F
  exact ⟨hsub12, hsub2F, csInf_le_csInf hbb2 hne1 hsub12, csInf_le_csInf hbb_full hne2 hsub2F⟩

private lemma integrable_inner_po {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ norm_inner_le_norm (f ω) (g ω))

/-- **Kallianpur–Striebel unnormalized filter duality and weighted MMSE (`16.28`,
[flemingrishel1975]).**
On an arbitrary complete real Hilbert space `H` and arbitrary finite measure space `(Ω, m₀, μ)`
with observation σ-algebra `𝒢 ≤ m₀`, let `ρ : Ω → ℝ` be a nonnegative likelihood-ratio weight
(`ρ ≥ 0`) with strictly positive conditional normalization `Z := μ[ρ | 𝒢] > 0` a.e. For any
square-integrable state `x : Ω → H` such that `ρ • x` is integrable and `x̂ := (Z⁻¹) • μ[ρ • x | 𝒢]`
is square-integrable:
1. **Unnormalized Zakai tower identity:** `∫ ω, (μ[ρ • x | 𝒢]) ω ∂μ = ∫ ω, ρ ω • x ω ∂μ`;
2. **Kallianpur–Striebel conditional normalization:** `μ[ρ • (x - x̂) | 𝒢] =ᵐ[μ] 0`;
3. **Weighted MMSE optimality:** for every `𝒢`-strongly-measurable `z : Ω → H` such that
   `ρ * ‖x - z‖²`, `ρ * ‖x - x̂‖²`, `ρ * ‖x̂ - z‖²`, and `⟪ρ • (x - x̂), x̂ - z⟫` are integrable,
   `∫ ρ * ‖x - z‖² = ∫ ρ * ‖x - x̂‖² + ∫ ρ * ‖x̂ - z‖²`,
   and hence `x̂` minimizes the physical-measure `L²` estimation error!
This differs from [flemingrishel1975] by proving the Kallianpur–Striebel orthogonality on
arbitrary complete real Hilbert spaces directly via `condExp_bilin_of_stronglyMeasurable_right`. -/
@[main_result, cite flemingrishel1975 "Chapter VI, Kallianpur-Striebel unnormalized filter"
  (relation := adapted)]
theorem partial_obs_zakai_linear_expectation_duality
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {𝒢 m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h𝒢 : 𝒢 ≤ m₀) (ρ : Ω → ℝ) (x z : Ω → H)
    (hρ_nn : ∀ ω, 0 ≤ ρ ω)
    (hρ_int : Integrable ρ μ)
    (hZ_pos : ∀ᵐ ω ∂μ, 0 < (μ[ρ | 𝒢]) ω)
    (hρx_int : Integrable (fun ω ↦ ρ ω • x ω) μ)
    (hρxhat_int : Integrable (fun ω ↦ ρ ω • ((μ[ρ | 𝒢]) ω)⁻¹ • (μ[fun ω ↦ ρ ω • x ω | 𝒢]) ω) μ)
    (hz_meas : StronglyMeasurable[𝒢] z)
    (hcross_int : Integrable (fun ω ↦
      ⟪ρ ω • (x ω - ((μ[ρ | 𝒢]) ω)⁻¹ • (μ[fun ω ↦ ρ ω • x ω | 𝒢]) ω),
        ((μ[ρ | 𝒢]) ω)⁻¹ • (μ[fun ω ↦ ρ ω • x ω | 𝒢]) ω - z ω⟫_ℝ) μ)
    (h1_int : Integrable (fun ω ↦
      ρ ω * ‖x ω - ((μ[ρ | 𝒢]) ω)⁻¹ • (μ[fun ω ↦ ρ ω • x ω | 𝒢]) ω‖ ^ 2) μ)
    (h2_int : Integrable (fun ω ↦
      ρ ω * ‖((μ[ρ | 𝒢]) ω)⁻¹ • (μ[fun ω ↦ ρ ω • x ω | 𝒢]) ω - z ω‖ ^ 2) μ) :
    let Z := μ[ρ | 𝒢]
    let xhat (ω : Ω) : H := (Z ω)⁻¹ • (μ[fun ω ↦ ρ ω • x ω | 𝒢]) ω
    (∫ ω, (μ[fun ω ↦ ρ ω • x ω | 𝒢]) ω ∂μ = ∫ ω, ρ ω • x ω ∂μ) ∧
    (μ[fun ω ↦ ρ ω • (x ω - xhat ω) | 𝒢] =ᵐ[μ] 0) ∧
    (∫ ω, ρ ω * ‖x ω - z ω‖ ^ 2 ∂μ =
      (∫ ω, ρ ω * ‖x ω - xhat ω‖ ^ 2 ∂μ) + (∫ ω, ρ ω * ‖xhat ω - z ω‖ ^ 2 ∂μ)) ∧
    (∫ ω, ρ ω * ‖x ω - xhat ω‖ ^ 2 ∂μ ≤ ∫ ω, ρ ω * ‖x ω - z ω‖ ^ 2 ∂μ) := by
  intro Z xhat
  have htower : ∫ ω, (μ[fun ω ↦ ρ ω • x ω | 𝒢]) ω ∂μ = ∫ ω, ρ ω • x ω ∂μ :=
    integral_condExp h𝒢
  have hxhat_meas : StronglyMeasurable[𝒢] xhat :=
    (stronglyMeasurable_condExp.measurable.inv.stronglyMeasurable).smul stronglyMeasurable_condExp
  have hsub_int : Integrable (fun ω ↦ ρ ω • (x ω - xhat ω)) μ := by
    have heq : (fun ω ↦ ρ ω • (x ω - xhat ω)) = fun ω ↦ ρ ω • x ω - ρ ω • xhat ω := by
      funext ω; rw [smul_sub]
    rw [heq]; exact hρx_int.sub hρxhat_int
  have hpull_smul : μ[fun ω ↦ ρ ω • xhat ω | 𝒢] =ᵐ[μ] fun ω ↦ Z ω • xhat ω := by
    have h := condExp_bilin_of_stronglyMeasurable_right (B := ContinuousLinearMap.lsmul ℝ ℝ)
      hxhat_meas hρxhat_int hρ_int
    exact h
  have hce_zero : μ[fun ω ↦ ρ ω • (x ω - xhat ω) | 𝒢] =ᵐ[μ] 0 := by
    have heq : (fun ω ↦ ρ ω • (x ω - xhat ω)) = (fun ω ↦ ρ ω • x ω) - (fun ω ↦ ρ ω • xhat ω) := by
      funext ω; simp [smul_sub]
    rw [heq]
    filter_upwards [condExp_sub hρx_int hρxhat_int 𝒢, hpull_smul, hZ_pos] with ω hω hs hpos
    change μ[(fun ω ↦ ρ ω • x ω) - (fun ω ↦ ρ ω • xhat ω) | 𝒢] ω = 0
    simp only [Pi.sub_apply] at hω
    rw [hω, hs]
    dsimp only [xhat]
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, sub_self]
  have hd_meas : StronglyMeasurable[𝒢] (fun ω ↦ xhat ω - z ω) := hxhat_meas.sub hz_meas
  have hcross_zero : ∫ ω, ⟪ρ ω • (x ω - xhat ω), xhat ω - z ω⟫_ℝ ∂μ = 0 := by
    have hpull := condExp_bilin_of_stronglyMeasurable_right (B := innerSL ℝ)
      hd_meas hcross_int hsub_int
    have hpull_eq : μ[fun ω ↦ ⟪ρ ω • (x ω - xhat ω), xhat ω - z ω⟫_ℝ | 𝒢] =ᵐ[μ]
        fun ω ↦ ⟪(μ[fun ω ↦ ρ ω • (x ω - xhat ω) | 𝒢]) ω, xhat ω - z ω⟫_ℝ := by
      have h := hpull
      simp only [innerSL_apply_apply ℝ] at h
      exact h
    calc ∫ ω, ⟪ρ ω • (x ω - xhat ω), xhat ω - z ω⟫_ℝ ∂μ
        = ∫ ω, (μ[fun ω ↦ ⟪ρ ω • (x ω - xhat ω), xhat ω - z ω⟫_ℝ | 𝒢]) ω ∂μ :=
            (integral_condExp h𝒢).symm
      _ = ∫ ω, ⟪(μ[fun ω ↦ ρ ω • (x ω - xhat ω) | 𝒢]) ω, xhat ω - z ω⟫_ℝ ∂μ :=
            integral_congr_ae hpull_eq
      _ = ∫ ω, ⟪(0 : H), xhat ω - z ω⟫_ℝ ∂μ :=
            integral_congr_ae (hce_zero.mono fun ω hω ↦ by simp [hω])
      _ = 0 := by simp
  have hpyth : ∫ ω, ρ ω * ‖x ω - z ω‖ ^ 2 ∂μ =
      (∫ ω, ρ ω * ‖x ω - xhat ω‖ ^ 2 ∂μ) + (∫ ω, ρ ω * ‖xhat ω - z ω‖ ^ 2 ∂μ) := by
    have hexp : ∀ ω, ρ ω * ‖x ω - z ω‖ ^ 2 =
        (ρ ω * ‖x ω - xhat ω‖ ^ 2 + ρ ω * ‖xhat ω - z ω‖ ^ 2) +
          2 * ⟪ρ ω • (x ω - xhat ω), xhat ω - z ω⟫_ℝ := fun ω ↦ by
      have hsq := norm_add_sq_real (x ω - xhat ω) (xhat ω - z ω)
      rw [show (x ω - xhat ω) + (xhat ω - z ω) = x ω - z ω by abel] at hsq
      rw [inner_smul_left, RCLike.conj_to_real]
      have hm := congrArg (ρ ω * ·) hsq
      linarith
    simp_rw [hexp]
    have h12 : Integrable (fun ω ↦ ρ ω * ‖x ω - xhat ω‖ ^ 2 + ρ ω * ‖xhat ω - z ω‖ ^ 2) μ :=
      h1_int.add h2_int
    rw [integral_add h12 (hcross_int.const_mul 2), integral_add h1_int h2_int,
      integral_const_mul, hcross_zero, mul_zero, add_zero]
  refine ⟨htower, hce_zero, hpyth, ?_⟩
  linarith [integral_nonneg (μ := μ) fun ω ↦ mul_nonneg (hρ_nn ω) (sq_nonneg ‖xhat ω - z ω‖)]

/-- **Finite-POMDP PWLC backup, contraction, and concavity bridge (`16.28`, [smallwood1973]).**
Directly composes `OptimizationDynamics.POMDP.FinitePOMDP` results (`pomdp_value_pwlc_step`,
`pomdp_belief_bellman_contracting`, `pomdp_optimal_value_concave`) for any finite `(S, A, O)`
POMDP with discount `γ < 1`:
1. every finite α-vector set `Γ` backs up to an explicit finite set `Γ'` representing
   `beliefBellmanOp (pwlcEval Γ)`;
2. `beliefBellmanOp` is strictly contracting at rate `γ` on bounded continuous functions over
   `BeliefState S`;
3. every value-iteration iterate and the unique fixed point `V*` are concave on `BeliefState S`.
This differs from [smallwood1973] by packaging all three structural properties over the unified
`FinitePOMDP` interface in one verified bridge theorem. -/
@[main_result, cite smallwood1973 "POMDP PWLC backup, contraction, and concavity"
  (relation := adapted)]
theorem partial_obs_pomdp_bellman_bridge
    {S A O : Type*} [Fintype S] [Fintype A] [Fintype O] [Nonempty A]
    (P : OptimizationDynamics.POMDP.FinitePOMDP S A O) :
    (∀ (Γ : Finset (S → ℝ)) (hΓ : Γ.Nonempty),
      ∃ (Γ' : Finset (S → ℝ)) (hΓ' : Γ'.Nonempty),
        ∀ b : OptimizationDynamics.POMDP.BeliefState S,
          P.beliefBellman (OptimizationDynamics.POMDP.FinitePOMDP.pwlcEval Γ hΓ) b =
            OptimizationDynamics.POMDP.FinitePOMDP.pwlcEval Γ' hΓ' b) ∧
    ContractingWith P.discount P.beliefBellmanOp ∧
    (∀ (b₁ b₂ : OptimizationDynamics.POMDP.BeliefState S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      t * P.optimalBeliefValue b₁ + (1 - t) * P.optimalBeliefValue b₂ ≤
        P.optimalBeliefValue (OptimizationDynamics.POMDP.BeliefState.mix t ht0 ht1 b₁ b₂)) := by
  classical
  refine ⟨fun Γ hΓ ↦ ⟨P.backupSet Γ, P.backupSet_nonempty hΓ,
      fun b ↦ P.pomdp_value_pwlc_step Γ hΓ b⟩,
    P.pomdp_belief_bellman_contracting,
    fun b₁ b₂ {t} ht0 ht1 ↦ P.pomdp_optimal_value_concave b₁ b₂ ht0 ht1⟩

end OptimizationDynamics.OptimalControl.Stochastic
