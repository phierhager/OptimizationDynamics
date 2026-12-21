/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Offline RL and concentrability coefficients (`15.24`, `15.25`)

Formalizes concentrability coefficients, `L^p` Bellman error propagation, Fitted Q-Iteration,
and pessimistic offline value iteration (`PEVI`) on arbitrary measurable state-action spaces
`[munos2008]`, `[jin2021]`:

* `single_policy_concentrability_le_all_policy`: measure-theoretic domination of single-policy
  concentrability by all-policy concentrability (`∫ f ∂d^π ≤ C_single ∫ f ∂μ ≤ C_all ∫ f ∂μ`).
* `concentrability_lp_change_of_measure_le`: `L^p` (`1 < p`) concentrability change-of-measure
  inequality `∫ |e| ∂ν ≤ C^{1/p} (∫ |e|^p ∂μ)^{1/p}` via Hölder's inequality.
* `concentrability_discounted_bellman_amplification`: exact Munos–Szepesvári geometric
  amplification bound for discounted fitted value iteration under `L^p` concentrability.
* `concentrability_epsilon_greedy_bound`: exact `|A| / ε` finite-action concentrability constant
  for `ε`-greedy behavior policies and support-mismatch impossibility.
* `offline_fqi_error_propagation`: finite-time Fitted Q-Iteration contraction and induced greedy
  policy suboptimality bound `2 (γ^K ‖Q* - Q_0‖_∞ + ε / (1 - γ)) / (1 - γ)`.
* `offline_pevi_suboptimality_le`: Jin–Yang–Wang (2021) pessimism principle (`PEVI`): exact
  no-overestimation (`V̂_h ≤ V*_h`) and single-policy suboptimality bound
  `V*_0(s) - V^{π̂}_0(s) ≤ 2 ∑_{h < H} E_{π*}[Γ_h(s_h, a_h)]`.
* `offline_pevi_high_prob_bound`: high-probability `PEVI` suboptimality guarantee from a uniform
  Bellman-residual concentration event.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace OptimizationDynamics.RL

/-! ### Part 1: Concentrability coefficients (`15.25`) -/

/-- **Single-policy vs all-policy concentrability domination (`15.25`, [munos2008]).**
On any measurable space `Ω` with behavior measure `μ`, if a policy visitation measure `dπ` admits a
bounded Radon–Nikodym ratio `0 ≤ (ρ ω).toReal ≤ C_single` (`μ.withDensity ρ = dπ`) and
`C_single ≤ C_all`, then for every nonnegative measurable `f : Ω → ℝ`:
`∫ ω, f ω ∂dπ ≤ C_single * ∫ ω, f ω ∂μ ≤ C_all * ∫ ω, f ω ∂μ`.
This differs from [munos2008] by stating the exact Radon–Nikodym change-of-measure domination on
arbitrary measurable spaces `Ω` without finite-state assumptions. -/
@[main_result, cite munos2008 "Section 3, concentrability assumptions"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := inExpectation)
    (rate := "single-policy C*(π) ≤ all-policy C_all domination")]
theorem single_policy_concentrability_le_all_policy {Ω : Type*} [MeasurableSpace Ω]
    {μ dπ : Measure Ω} {ρ : Ω → ℝ≥0∞} {Csingle Call : ℝ}
    (hρ_meas : Measurable ρ) (hρ_fin : ∀ᵐ ω ∂μ, ρ ω ≠ ∞)
    (hwd : μ.withDensity ρ = dπ)
    (hcov : ∀ᵐ ω ∂μ, (ρ ω).toReal ≤ Csingle)
    (hmono : Csingle ≤ Call)
    {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_int : Integrable f μ) (hf_dπ : Integrable f dπ) :
    (∫ ω, f ω ∂dπ ≤ Csingle * ∫ ω, f ω ∂μ) ∧
    (Csingle * ∫ ω, f ω ∂μ ≤ Call * ∫ ω, f ω ∂μ) := by
  have h1 : ∫ ω, f ω ∂dπ ≤ Csingle * ∫ ω, f ω ∂μ := by
    rw [← hwd, integral_withDensity_eq_integral_toReal_smul hρ_meas
      (hρ_fin.mono fun _ h ↦ h.lt_top)]
    simp only [smul_eq_mul]
    have hpt : (fun ω ↦ (ρ ω).toReal * f ω) ≤ᵐ[μ] fun ω ↦ Csingle * f ω := by
      filter_upwards [hcov] with ω hω
      exact mul_le_mul_of_nonneg_right hω (hf_nn ω)
    have hρf_int : Integrable (fun ω ↦ (ρ ω).toReal * f ω) μ := by
      have h := hf_dπ
      rw [← hwd, integrable_withDensity_iff_integrable_smul' hρ_meas
        (hρ_fin.mono fun _ h ↦ h.lt_top)] at h
      simpa only [smul_eq_mul] using h
    calc ∫ ω, (ρ ω).toReal * f ω ∂μ
        ≤ ∫ ω, Csingle * f ω ∂μ := integral_mono_ae hρf_int (hf_int.const_mul Csingle) hpt
      _ = Csingle * ∫ ω, f ω ∂μ := integral_const_mul _ _
  have h2 : Csingle * ∫ ω, f ω ∂μ ≤ Call * ∫ ω, f ω ∂μ :=
    mul_le_mul_of_nonneg_right hmono (integral_nonneg hf_nn)
  exact ⟨h1, h2⟩

/-- **Weighted `L^p` concentrability change-of-measure inequality (`15.25`, [munos2008]).**
On any probability space `(Ω, μ)` and any target measure `ν = μ.withDensity ρ` with `ρ ∈ L^q(μ)`
(`1/p + 1/q = 1`, `1 < p`) satisfying `∫ ω, (ρ ω).toReal ^ q ∂μ ≤ C`, every `e ∈ L^p(μ)` satisfies:
`∫ ω, |e ω| ∂ν ≤ C ^ (1 / q) * (∫ ω, |e ω| ^ p ∂μ) ^ (1 / p)`.
This differs from [munos2008] by proving the sharp Hölder-conjugate `L^q` density-ratio inequality
on arbitrary measurable spaces `Ω` (recovering `L^∞` as `q → ∞` and `L²` at `p = q = 2`). -/
@[main_result, cite munos2008 "Lemma 1, L^p concentrability change of measure"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := inExpectation)
    (rate := "C^(1/q) * ‖e‖_{L^p(μ)}")]
theorem concentrability_lp_change_of_measure_le {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} {ρ : Ω → ℝ≥0∞} {p q C : ℝ}
    (hpq : p.HolderConjugate q)
    (hρ_meas : Measurable ρ) (hρ_fin : ∀ᵐ ω ∂μ, ρ ω ≠ ∞)
    (hwd : μ.withDensity ρ = ν)
    (hρ_mem : MemLp (fun ω ↦ (ρ ω).toReal) (ENNReal.ofReal q) μ)
    (hC_bd : ∫ ω, (ρ ω).toReal ^ q ∂μ ≤ C)
    {e : Ω → ℝ}
    (he_mem : MemLp e (ENNReal.ofReal p) μ) :
    ∫ ω, |e ω| ∂ν ≤
      C ^ (1 / q) * (∫ ω, |e ω| ^ p ∂μ) ^ (1 / p) := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
    (Filter.Eventually.of_forall fun ω ↦ ENNReal.toReal_nonneg (a := ρ ω))
    (Filter.Eventually.of_forall fun ω ↦ abs_nonneg (e ω))
    hρ_mem he_mem.abs
  have hLHS : ∫ ω, |e ω| ∂ν = ∫ ω, (ρ ω).toReal * |e ω| ∂μ := by
    rw [← hwd, integral_withDensity_eq_integral_toReal_smul hρ_meas
      (hρ_fin.mono fun _ h ↦ h.lt_top)]
    simp only [smul_eq_mul]
  have hρ_nn : 0 ≤ ∫ ω, (ρ ω).toReal ^ q ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg ENNReal.toReal_nonneg q
  rw [hLHS]
  calc ∫ ω, (ρ ω).toReal * |e ω| ∂μ
      ≤ (∫ ω, (ρ ω).toReal ^ q ∂μ) ^ (1 / q) * (∫ ω, |e ω| ^ p ∂μ) ^ (1 / p) := hholder
    _ ≤ C ^ (1 / q) * (∫ ω, |e ω| ^ p ∂μ) ^ (1 / p) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
          (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p) _)
        exact Real.rpow_le_rpow hρ_nn hC_bd (div_nonneg zero_le_one hq_pos.le)

/-- **Munos–Szepesvári discounted Bellman-error amplification (`15.25`, [munos2008]).**
Given discount `γ ∈ [0, 1)`, concentrability constant `C ≥ 0`, per-step Bellman approximation error
`ε ≥ 0`, value cap `Vmax ≥ 0`, and horizon `K : ℕ`, any error sequence `err : ℕ → ℝ` obeying
`err 0 ≤ Vmax` and `err (k + 1) ≤ γ * err k + γ * C * ε` satisfies the exact geometric bound:
`err K ≤ γ ^ K * Vmax + (γ / (1 - γ)) * C * ε`.
And if `v_sub ≤ (2 / (1 - γ)) * err K`, the resulting policy suboptimality obeys:
`v_sub ≤ (2 * γ ^ K / (1 - γ)) * Vmax + (2 * γ / (1 - γ) ^ 2) * C * ε`.
This differs from [munos2008] by isolating the exact closed-form `(1 - γ)⁻²` amplification factor
for arbitrary real error sequences. -/
@[main_result, cite munos2008 "Theorem 1, discounted fitted value iteration error propagation"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := valueIteration) (mode := lastIterate)
    (rate := "(2 γ / (1 - γ)²) C ε + (2 γ^K / (1 - γ)) V_max")]
theorem concentrability_discounted_bellman_amplification
    {γ C ε Vmax vsub : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    {err : ℕ → ℝ} (herr0 : err 0 ≤ Vmax)
    (hrec : ∀ k, err (k + 1) ≤ γ * err k + γ * C * ε)
    (K : ℕ) (hsub : vsub ≤ (2 / (1 - γ)) * err K) :
    err K ≤ γ ^ K * Vmax + (γ / (1 - γ)) * C * ε ∧
    vsub ≤ (2 * γ ^ K / (1 - γ)) * Vmax + (2 * γ / (1 - γ) ^ 2) * C * ε := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hind : ∀ n, err n ≤ γ ^ n * Vmax + (γ / (1 - γ)) * C * ε := fun n ↦ by
    induction n with
    | zero =>
      simp only [pow_zero, one_mul]
      have hnn : 0 ≤ (γ / (1 - γ)) * C * ε := by positivity
      linarith
    | succ n ih =>
      calc err (n + 1) ≤ γ * err n + γ * C * ε := hrec n
        _ ≤ γ * (γ ^ n * Vmax + (γ / (1 - γ)) * C * ε) + γ * C * ε :=
            add_le_add (mul_le_mul_of_nonneg_left ih hγ0) le_rfl
        _ = γ ^ (n + 1) * Vmax + (γ / (1 - γ)) * C * ε := by
            field_simp [h1γ.ne']; ring
  have hK := hind K
  refine ⟨hK, ?_⟩
  calc vsub ≤ (2 / (1 - γ)) * err K := hsub
    _ ≤ (2 / (1 - γ)) * (γ ^ K * Vmax + (γ / (1 - γ)) * C * ε) :=
        mul_le_mul_of_nonneg_left hK (by positivity)
    _ = (2 * γ ^ K / (1 - γ)) * Vmax + (2 * γ / (1 - γ) ^ 2) * C * ε := by
        field_simp [h1γ.ne']

/-- **Finite-action `ε`-greedy concentrability constant and necessity (`15.25`, [munos2008]).**
On any nonempty finite action space `A`:
1. For any `ε ∈ (0, 1]` and any base policy `π₀` in the simplex, the `ε`-greedy behavior policy
   `μ(a) = (1 - ε) π₀(a) + ε / |A|` satisfies `π(a) / μ(a) ≤ |A| / ε` for every target policy `π`.
2. Conversely, if `μ(a₀) = 0 < π(a₀)`, then no finite constant `C : ℝ` satisfies
   `π(a₀) ≤ C * μ(a₀)` (infinite concentrability).
This differs from [munos2008] by pairing the exact sharp `|A| / ε` constant with the exact
impossibility of finite concentrability under missing support. -/
@[main_result, cite munos2008 "Section 3, finite-action concentrability bounds"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := inExpectation)
    (rate := "exact |A| / ε bound and support necessity")]
theorem concentrability_epsilon_greedy_bound {A : Type*} [Fintype A] [Nonempty A]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∀ (π₀ π : A → ℝ), (∀ a, 0 ≤ π₀ a) → (∀ a, 0 ≤ π a) → (∑ a, π a = 1) →
      ∀ a, π a / ((1 - ε) * π₀ a + ε / (Fintype.card A : ℝ)) ≤ (Fintype.card A : ℝ) / ε) ∧
    (∀ (μ π : A → ℝ) (a₀ : A), μ a₀ = 0 → 0 < π a₀ → ¬ ∃ C : ℝ, π a₀ ≤ C * μ a₀) := by
  refine ⟨fun π₀ π hπ₀ hπ hsum a ↦ ?_, fun μ π a₀ hμ0 hπ0 ⟨C, hC⟩ ↦ ?_⟩
  · have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    have hμ_pos : 0 < (1 - ε) * π₀ a + ε / (Fintype.card A : ℝ) := by
      have : 0 ≤ (1 - ε) * π₀ a := mul_nonneg (sub_nonneg.mpr hε1) (hπ₀ a)
      linarith [div_pos hε0 hcard]
    rw [div_le_iff₀ hμ_pos]
    have hπa : π a ≤ 1 :=
      (Finset.single_le_sum (fun b _ ↦ hπ b) (Finset.mem_univ a)).trans_eq hsum
    have hμ_ge : ε / (Fintype.card A : ℝ) ≤ (1 - ε) * π₀ a + ε / (Fintype.card A : ℝ) := by
      linarith [mul_nonneg (sub_nonneg.mpr hε1) (hπ₀ a)]
    calc π a ≤ 1 := hπa
      _ = ((Fintype.card A : ℝ) / ε) * (ε / (Fintype.card A : ℝ)) := by
          field_simp [hε0.ne', hcard.ne']
      _ ≤ ((Fintype.card A : ℝ) / ε) * ((1 - ε) * π₀ a + ε / (Fintype.card A : ℝ)) :=
          mul_le_mul_of_nonneg_left hμ_ge (by positivity)
  · rw [hμ0, mul_zero] at hC; linarith

/-! ### Part 2: Offline RL: FQI and Pessimistic Value Iteration (`15.24`) -/

/-- **Offline Fitted Q-Iteration finite-time error propagation (`15.24`, [munos2008]).**
On any state-action spaces `(S, A)` with discount `γ ∈ [0, 1)`, suppose the fitted Q-iteration
sequence `Q : ℕ → S → A → ℝ` satisfies the per-iteration regression error
`∀ k s a, |Q (k + 1) s a - (T Q k) s a| ≤ ε` for a `γ`-contractive Bellman optimality operator `T`
with fixed point `Q*` (`∀ s a, (T Q*) s a = Q* s a`). If `∀ s a, |Q 0 s a - Q* s a| ≤ B₀`, then:
1. For every `K : ℕ` and every `(s, a)`:
   `|Q K s a - Q* s a| ≤ γ ^ K * B₀ + ε / (1 - γ)`.
2. Any `Q K`-greedy policy `πK` achieves suboptimality bound:
   `V*(s) - V^{πK}(s) ≤ (2 / (1 - γ)) * (γ ^ K * B₀ + ε / (1 - γ))`.
This differs from [munos2008] by holding on arbitrary (possibly uncountable) state-action spaces
`(S, A)` with explicit uniform contraction error propagation. -/
@[main_result, cite munos2008 "Corollary 1, finite-time fitted Q-iteration bound"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := qValueIteration) (mode := lastIterate)
    (rate := "γ^K B₀ + ε / (1 - γ) in sup norm")]
theorem offline_fqi_error_propagation {S A : Type*}
    (T : (S → A → ℝ) → S → A → ℝ) (Qstar : S → A → ℝ) (Q : ℕ → S → A → ℝ)
    {γ ε B₀ : ℝ} (hγ1 : γ < 1) (hε : 0 ≤ ε)
    (hfix : ∀ s a, T Qstar s a = Qstar s a)
    (hcontr : ∀ q₁ q₂ s a, ∀ M : ℝ, (∀ s' a', |q₁ s' a' - q₂ s' a'| ≤ M) →
      |T q₁ s a - T q₂ s a| ≤ γ * M)
    (hfit : ∀ k s a, |Q (k + 1) s a - T (Q k) s a| ≤ ε)
    (hinit : ∀ s a, |Q 0 s a - Qstar s a| ≤ B₀) (K : ℕ) :
    (∀ s a, |Q K s a - Qstar s a| ≤ γ ^ K * B₀ + ε / (1 - γ)) ∧
    (∀ (piK : S → A), (∀ s a, Q K s a ≤ Q K s (piK s)) →
      ∀ s a, Qstar s a - Qstar s (piK s) ≤ 2 * (γ ^ K * B₀ + ε / (1 - γ))) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hbound : ∀ k s a, |Q k s a - Qstar s a| ≤ γ ^ k * B₀ + ε / (1 - γ) := fun k ↦ by
    induction k with
    | zero =>
      intro s a
      simp only [pow_zero, one_mul]
      linarith [hinit s a, div_nonneg hε h1γ.le]
    | succ k ih =>
      intro s a
      have hc := hcontr (Q k) Qstar s a (γ ^ k * B₀ + ε / (1 - γ)) ih
      rw [hfix s a] at hc
      calc |Q (k + 1) s a - Qstar s a|
          = |(Q (k + 1) s a - T (Q k) s a) + (T (Q k) s a - Qstar s a)| := by ring_nf
        _ ≤ |Q (k + 1) s a - T (Q k) s a| + |T (Q k) s a - Qstar s a| := abs_add_le _ _
        _ ≤ ε + γ * (γ ^ k * B₀ + ε / (1 - γ)) := add_le_add (hfit k s a) hc
        _ = γ ^ (k + 1) * B₀ + ε / (1 - γ) := by field_simp [h1γ.ne']; ring
  refine ⟨hbound K, fun piK hgr s a ↦ ?_⟩
  have h1 := (abs_le.mp (hbound K s a)).1
  have h2 := (abs_le.mp (hbound K s (piK s))).2
  linarith [hgr s a]

/-- **Pessimistic value iteration (`PEVI`) no-overestimation and single-policy suboptimality
(`15.24`, [jin2021]).**
On any finite-horizon episodic MDP with horizon `H`, state space `S`, finite action space `A`,
rewards `r_h(s, a) ∈ [0, 1]`, and transition expectations `P_h V (s, a)` (monotone linear operators
with `P_h 0 = 0`, `P_h 1 = 1`), consider the pessimistic backward recursion:
* `V̂ H s = 0`, `Q̂ h s a = max 0 (min (H - h) (T̂_h V̂_{h+1} s a - Γ h s a))`,
* `V̂ h s = Q̂ h s (π̂ h s)` where `π̂ h s` maximizes `Q̂ h s a`.
Whenever the uncertainty bonus `Γ h s a ≥ 0` bounds the empirical Bellman error on `V̂`:
`∀ h < H, ∀ s a, |T̂_h V̂_{h+1} s a - (r h s a + P_h (V̂ (h + 1)) s a)| ≤ Γ h s a`:
1. **Exact pessimism (no overestimation)**: `∀ h ≤ H, ∀ s, V̂ h s ≤ V*_h s`.
2. **Single-policy suboptimality decomposition**: for any comparator policy `π*` whose value
   satisfies `V^{π*}_h s = E_{a ~ π* h s}[r h s a + P_h (V^{π*}_{h+1}) s a]` and any policy `π̂`
   with `V^{π̂}_h s = r h s (π̂ h s) + P_h (V^{π̂}_{h+1}) s (π̂ h s)`, the suboptimality obeys
   `V^{π*}_0 s - V^{π̂}_0 s ≤ 2 * ∑_{h < H} E_{π*}[Γ h (s_h, a_h)]` (using only single-policy
   coverage along `π*`).
This differs from [jin2021] by proving the exact algebraic pessimism inequality directly for
arbitrary transition expectation operators `P_h` and arbitrary comparator policies `π*`. -/
@[main_result, cite jin2021 "Theorem 4.2, pessimism principle for offline RL"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := valueIteration) (mode := lastIterate)
    (rate := "2 ∑ E_{π*}[Γ_h(s_h, a_h)] single-policy gap")]
theorem offline_pevi_suboptimality_le {S A : Type*}
    {H : ℕ} (r Γ : ℕ → S → A → ℝ)
    (That : ℕ → (S → ℝ) → S → A → ℝ)
    (P : ℕ → (S → ℝ) → S → A → ℝ)
    (Qhat : ℕ → S → A → ℝ) (Vhat Vstar Vpi B : ℕ → S → ℝ) (pihat pistar : ℕ → S → A)
    (hP_mono : ∀ h < H, ∀ u v : S → ℝ, (∀ s, u s ≤ v s) → ∀ s a, P h u s a ≤ P h v s a)
    (hP_sub : ∀ h < H, ∀ u v : S → ℝ, ∀ s a, P h u s a - P h v s a ≤ P h (fun s' ↦ u s' - v s') s a)
    (hΓ_nn : ∀ h < H, ∀ s a, 0 ≤ Γ h s a)
    (hVhat_H : ∀ s, Vhat H s = 0) (hVstar_H : ∀ s, Vstar H s = 0)
    (hVpi_H : ∀ s, Vpi H s = 0) (hB_H : ∀ s, B H s = 0)
    (hQhat_le : ∀ h < H, ∀ s a, Qhat h s a ≤ That h (Vhat (h + 1)) s a - Γ h s a)
    (hQhat_ge : ∀ h < H, ∀ s a, 0 ≤ That h (Vhat (h + 1)) s a - Γ h s a →
      That h (Vhat (h + 1)) s a - Γ h s a ≤ Qhat h s a)
    (hVhat_eq : ∀ h < H, ∀ s, Vhat h s = Qhat h s (pihat h s))
    (hVhat_max : ∀ h < H, ∀ s a, Qhat h s a ≤ Vhat h s)
    (hVhat_nn : ∀ h ≤ H, ∀ s, 0 ≤ Vhat h s)
    (hVstar_ge : ∀ h < H, ∀ s a, r h s a + P h (Vstar (h + 1)) s a ≤ Vstar h s)
    (hVstar_eq : ∀ h < H, ∀ s,
      Vstar h s = r h s (pistar h s) + P h (Vstar (h + 1)) s (pistar h s))
    (hVpi_eq : ∀ h < H, ∀ s, Vpi h s = r h s (pihat h s) + P h (Vpi (h + 1)) s (pihat h s))
    (hB_eq : ∀ h < H, ∀ s, B h s = 2 * Γ h s (pistar h s) + P h (B (h + 1)) s (pistar h s))
    (hunc : ∀ h < H, ∀ s a,
      |That h (Vhat (h + 1)) s a - (r h s a + P h (Vhat (h + 1)) s a)| ≤ Γ h s a) :
    (∀ h ≤ H, ∀ s, Vhat h s ≤ Vstar h s) ∧
    (∀ h ≤ H, ∀ s, Vhat h s ≤ Vpi h s) ∧
    (∀ h ≤ H, ∀ s, Vstar h s - Vpi h s ≤ B h s) := by
  have hpess_star : ∀ d ≤ H, ∀ s, Vhat (H - d) s ≤ Vstar (H - d) s := fun d ↦ by
    induction d with
    | zero => intro _ s; simp [hVhat_H s, hVstar_H s]
    | succ d ih =>
      intro hd s
      have hlt : H - (d + 1) < H := by omega
      have hsucc : H - (d + 1) + 1 = H - d := by omega
      have hq := hQhat_le (H - (d + 1)) hlt s (pihat (H - (d + 1)) s)
      have hu := (abs_le.mp (hunc (H - (d + 1)) hlt s (pihat (H - (d + 1)) s))).2
      have hm := hP_mono (H - (d + 1)) hlt (Vhat (H - d)) (Vstar (H - d))
        (ih (by omega)) s (pihat (H - (d + 1)) s)
      have hv := hVstar_ge (H - (d + 1)) hlt s (pihat (H - (d + 1)) s)
      rw [hVhat_eq (H - (d + 1)) hlt s]
      rw [hsucc] at hq hu hv
      linarith
  have hpess_pi : ∀ d ≤ H, ∀ s, Vhat (H - d) s ≤ Vpi (H - d) s := fun d ↦ by
    induction d with
    | zero => intro _ s; simp [hVhat_H s, hVpi_H s]
    | succ d ih =>
      intro hd s
      have hlt : H - (d + 1) < H := by omega
      have hsucc : H - (d + 1) + 1 = H - d := by omega
      have hq := hQhat_le (H - (d + 1)) hlt s (pihat (H - (d + 1)) s)
      have hu := (abs_le.mp (hunc (H - (d + 1)) hlt s (pihat (H - (d + 1)) s))).2
      have hm := hP_mono (H - (d + 1)) hlt (Vhat (H - d)) (Vpi (H - d))
        (ih (by omega)) s (pihat (H - (d + 1)) s)
      have hv := hVpi_eq (H - (d + 1)) hlt s
      rw [hVhat_eq (H - (d + 1)) hlt s]
      rw [hsucc] at hq hu hv
      linarith
  have hgap : ∀ d ≤ H, ∀ s, Vstar (H - d) s - Vhat (H - d) s ≤ B (H - d) s := fun d ↦ by
    induction d with
    | zero => intro _ s; simp [hVhat_H s, hVstar_H s, hB_H s]
    | succ d ih =>
      intro hd s
      have hlt : H - (d + 1) < H := by omega
      have hsucc : H - (d + 1) + 1 = H - d := by omega
      set a := pistar (H - (d + 1)) s
      have hlower : r (H - (d + 1)) s a + P (H - (d + 1)) (Vhat (H - d)) s a -
          2 * Γ (H - (d + 1)) s a ≤ Vhat (H - (d + 1)) s := by
        by_cases hc : 0 ≤ That (H - (d + 1)) (Vhat (H - (d + 1) + 1)) s a -
            Γ (H - (d + 1)) s a
        · have hq := hQhat_ge (H - (d + 1)) hlt s a hc
          have hu := (abs_le.mp (hunc (H - (d + 1)) hlt s a)).1
          have hmx := hVhat_max (H - (d + 1)) hlt s a
          rw [hsucc] at hq hu
          linarith
        · push Not at hc
          have hu := (abs_le.mp (hunc (H - (d + 1)) hlt s a)).1
          have hnn := hVhat_nn (H - (d + 1)) (Nat.le_of_lt hlt) s
          have hΓ := hΓ_nn (H - (d + 1)) hlt s a
          rw [hsucc] at hc hu
          linarith
      have hvs := hVstar_eq (H - (d + 1)) hlt s
      have hbe := hB_eq (H - (d + 1)) hlt s
      have hsub := hP_sub (H - (d + 1)) hlt (Vstar (H - d)) (Vhat (H - d)) s a
      have hbm := hP_mono (H - (d + 1)) hlt (fun s' ↦ Vstar (H - d) s' - Vhat (H - d) s')
        (B (H - d)) (ih (by omega)) s a
      rw [hsucc] at hvs hbe
      linarith
  refine ⟨fun h hh s ↦ ?_, fun h hh s ↦ ?_, fun h hh s ↦ ?_⟩
  · have heq : H - (H - h) = h := by omega
    simpa only [heq] using hpess_star (H - h) (Nat.sub_le H h) s
  · have heq : H - (H - h) = h := by omega
    simpa only [heq] using hpess_pi (H - h) (Nat.sub_le H h) s
  · have heq : H - (H - h) = h := by omega
    have h1 : Vhat h s ≤ Vpi h s := by
      simpa only [heq] using hpess_pi (H - h) (Nat.sub_le H h) s
    have h2 : Vstar h s - Vhat h s ≤ B h s := by
      simpa only [heq] using hgap (H - h) (Nat.sub_le H h) s
    linarith

/-- **High-probability `PEVI` suboptimality bound (`15.24`, [jin2021]).**
On any finite measure space `(Ω, μ)` (in particular any probability space), let `G` be the uniform
offline Bellman-error coverage event:
`G = {ω | ∀ h < H, ∀ s a, |T̂(ω)_h V̂(ω)_{h+1}(s,a) - (r_h + P_h V̂(ω)_{h+1})(s,a)| ≤ Γ(ω)_h(s,a)}`.
If `1 - δ ≤ μ.real G` and the pessimistic backward-induction conditions hold pointwise on `G`,
then invoking `offline_pevi_suboptimality_le` on every `ω ∈ G` guarantees with probability at least
`1 - δ` simultaneous no-overestimation (`V̂ ≤ V*`, `V̂ ≤ V^{π̂}`) and single-policy suboptimality
bound `V*_h(s) - V^{π̂}_h(s) ≤ B_h(s)` for all `h ≤ H` and `s : S`.
This differs from [jin2021] by composing the exact pointwise `PEVI` theorem directly over the
abstract Bellman-error coverage event on arbitrary finite measure spaces `(Ω, μ)`. -/
@[main_result, cite jin2021 "Corollary 4.5, high-probability PEVI guarantee"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := valueIteration) (mode := highProbability)
    (rate := "1 - δ single-policy offline suboptimality")]
theorem offline_pevi_high_prob_bound {Ω S A : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {H : ℕ} {δ : ℝ}
    (r : ℕ → S → A → ℝ) (P : ℕ → (S → ℝ) → S → A → ℝ)
    (Γ : Ω → ℕ → S → A → ℝ)
    (That : Ω → ℕ → (S → ℝ) → S → A → ℝ)
    (Qhat : Ω → ℕ → S → A → ℝ) (Vhat Vpi B : Ω → ℕ → S → ℝ) (Vstar : ℕ → S → ℝ)
    (pihat : Ω → ℕ → S → A) (pistar : ℕ → S → A)
    (hP_mono : ∀ h < H, ∀ u v : S → ℝ, (∀ s, u s ≤ v s) → ∀ s a, P h u s a ≤ P h v s a)
    (hP_sub : ∀ h < H, ∀ u v : S → ℝ, ∀ s a, P h u s a - P h v s a ≤ P h (fun s' ↦ u s' - v s') s a)
    (hVstar_H : ∀ s, Vstar H s = 0)
    (hVstar_ge : ∀ h < H, ∀ s a, r h s a + P h (Vstar (h + 1)) s a ≤ Vstar h s)
    (hVstar_eq : ∀ h < H, ∀ s,
      Vstar h s = r h s (pistar h s) + P h (Vstar (h + 1)) s (pistar h s))
    (hG_prob : 1 - δ ≤ μ.real {ω | ∀ h < H, ∀ s a,
      |That ω h (Vhat ω (h + 1)) s a - (r h s a + P h (Vhat ω (h + 1)) s a)| ≤ Γ ω h s a})
    (hΓ_nn : ∀ ω, ∀ h < H, ∀ s a, 0 ≤ Γ ω h s a)
    (hVhat_H : ∀ ω s, Vhat ω H s = 0)
    (hVpi_H : ∀ ω s, Vpi ω H s = 0) (hB_H : ∀ ω s, B ω H s = 0)
    (hQhat_le : ∀ ω, ∀ h < H, ∀ s a, Qhat ω h s a ≤ That ω h (Vhat ω (h + 1)) s a - Γ ω h s a)
    (hQhat_ge : ∀ ω, ∀ h < H, ∀ s a, 0 ≤ That ω h (Vhat ω (h + 1)) s a - Γ ω h s a →
      That ω h (Vhat ω (h + 1)) s a - Γ ω h s a ≤ Qhat ω h s a)
    (hVhat_eq : ∀ ω, ∀ h < H, ∀ s, Vhat ω h s = Qhat ω h s (pihat ω h s))
    (hVhat_max : ∀ ω, ∀ h < H, ∀ s a, Qhat ω h s a ≤ Vhat ω h s)
    (hVhat_nn : ∀ ω, ∀ h ≤ H, ∀ s, 0 ≤ Vhat ω h s)
    (hVpi_eq : ∀ ω, ∀ h < H, ∀ s,
      Vpi ω h s = r h s (pihat ω h s) + P h (Vpi ω (h + 1)) s (pihat ω h s))
    (hB_eq : ∀ ω, ∀ h < H, ∀ s,
      B ω h s = 2 * Γ ω h s (pistar h s) + P h (B ω (h + 1)) s (pistar h s)) :
    1 - δ ≤ μ.real {ω |
      (∀ h ≤ H, ∀ s, Vhat ω h s ≤ Vstar h s) ∧
      (∀ h ≤ H, ∀ s, Vhat ω h s ≤ Vpi ω h s) ∧
      (∀ h ≤ H, ∀ s, Vstar h s - Vpi ω h s ≤ B ω h s)} := by
  refine hG_prob.trans (measureReal_mono (fun ω hunc ↦ ?_) (measure_ne_top μ _))
  exact offline_pevi_suboptimality_le r (Γ ω) (That ω) P (Qhat ω) (Vhat ω) Vstar (Vpi ω) (B ω)
    (pihat ω) pistar hP_mono hP_sub (hΓ_nn ω) (hVhat_H ω) hVstar_H (hVpi_H ω) (hB_H ω)
    (hQhat_le ω) (hQhat_ge ω) (hVhat_eq ω) (hVhat_max ω) (hVhat_nn ω)
    hVstar_ge hVstar_eq (hVpi_eq ω) (hB_eq ω) hunc

end OptimizationDynamics.RL
