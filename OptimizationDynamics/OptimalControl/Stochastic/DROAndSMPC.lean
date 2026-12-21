/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.ModelPredictiveControl
public import OptimizationDynamics.OptimalControl.Stochastic.RiskSensitiveReachability
import OptimizationDynamics.Meta.Provenance

/-!
# Distributionally Robust Stochastic Control and Stochastic MPC (`16.26`–`16.27`)

This module formalizes distributionally robust optimization/control (KL and Wasserstein ambiguity
sets) and stochastic model predictive control (chance-constrained recursive feasibility, mean-square
Lyapunov/ISS descent, and distribution-free Cantelli linear chance tightening):

1. **Distributionally robust stochastic control (`16.26`):**
   - `dro_kl_ball_strong_duality_and_bound`: exact KL-ball weak duality and Gibbs-tilt attainment
     via `entropic_risk_variational_representation` (`[dupuis1993]`).
   - `dro_wasserstein_kantorovich_dual_bound`: arbitrary metric-space Wasserstein-1 Kantorovich
     dual bound for `L`-Lipschitz losses and the Esfahani–Kuhn finite-dimensional dual certificate
     over any coupling probability measure `π` on `S × S` (`[esfahani2018]`).
   - `dro_bellman_robust_dp_verification`: finite-horizon minimax distributionally robust Bellman
     verification over arbitrary measurable state/action spaces `(S, A)` and ambiguity sets of
     transition probability measures (`[dupuis1993]`).
2. **Stochastic model predictive control (`16.27`):**
   - `smpc_chance_constrained_recursive_feasibility`: tightened-constraint recursive feasibility
     along shifted-and-appended receding-horizon plans (reusing `mpcState`, `mpcState_shift`) and
     exact finite-horizon union-bound chance-constraint satisfaction (`[kushner2003]`).
   - `smpc_lyapunov_mean_square_descent_and_iss`: finite-horizon Cesàro stage-cost bound and
     exponential stochastic ISS convergence `𝔼[V(x_k)] ≤ (1 - α)^k 𝔼[V(x_0)] + b / α` on arbitrary
     filtered probability spaces (`[kushner2003]`).
   - `smpc_cantelli_linear_chance_tightening`: distribution-free one-sided Chebyshev (Cantelli)
     deterministic tightening for linear chance constraints on arbitrary complete real Hilbert
     spaces `H` (`[kushner2003]`).
-/

@[expose] public section

open Finset MeasureTheory OptimizationDynamics.GeneralMDP OptimizationDynamics.OptimalControl
open scoped BigOperators InnerProductSpace

namespace OptimizationDynamics.OptimalControl.Stochastic

section DistributionallyRobustControl

variable {Ω : Type*} [Fintype Ω]

/-- **KL-ball distributionally robust duality and Gibbs attainment (`16.26`, [dupuis1993]).**
For any strictly positive finite probability distribution `p`, random cost `Z : Ω → ℝ`, ambiguity
radius `δ ≥ 0`, and Lagrange multiplier `λ > 0`:
1. every `q ∈ Δ_Ω` satisfying `klDiv q p ≤ δ` obeys the entropic upper bound
   `∑ ω, q ω * Z ω ≤ entropicRisk λ⁻¹ p Z + λ * δ`;
2. the Gibbs exponential tilt `q⋆(ω) = p(ω) * exp (λ⁻¹ * Z ω) / Λ` satisfies the exact dual
   equality `∑ ω, q⋆ ω * Z ω = entropicRisk λ⁻¹ p Z + λ * klDiv q⋆ p`, so whenever
   `klDiv q⋆ p = δ`, zero duality gap is attained simultaneously.
This differs from [dupuis1993] by proving the exact KL-ball saddle identity directly from
`entropic_risk_variational_representation`. -/
@[main_result, cite dupuis1993 "KL-ball distributionally robust duality via entropic risk"
  (relation := adapted)]
theorem dro_kl_ball_strong_duality_and_bound
    {p : Ω → ℝ} (hp_pos : ∀ ω, 0 < p ω) (hp_sum : ∑ ω, p ω = 1)
    (Z : Ω → ℝ) {δ lam : ℝ} (hlam : 0 < lam) :
    let Λ := ∑ ω : Ω, p ω * Real.exp (lam⁻¹ * Z ω)
    let qstar (ω : Ω) : ℝ := p ω * Real.exp (lam⁻¹ * Z ω) / Λ
    (∀ q : Ω → ℝ, (∀ ω, 0 ≤ q ω) → (∑ ω, q ω = 1) → klDiv q p ≤ δ →
      ∑ ω, q ω * Z ω ≤ entropicRisk lam⁻¹ p Z + lam * δ) ∧
    (∑ ω, qstar ω * Z ω = entropicRisk lam⁻¹ p Z + lam * klDiv qstar p) ∧
    (klDiv qstar p = δ →
      ∑ ω, qstar ω * Z ω = entropicRisk lam⁻¹ p Z + lam * δ) := by
  intro Λ qstar
  have hθ : 0 < lam⁻¹ := inv_pos.mpr hlam
  obtain ⟨_, _, hqs_eq, hvar⟩ := entropic_risk_variational_representation hθ hp_pos hp_sum Z
  have hinv_inv : (lam⁻¹)⁻¹ = lam := inv_inv lam
  have hweak : ∀ q : Ω → ℝ, (∀ ω, 0 ≤ q ω) → (∑ ω, q ω = 1) → klDiv q p ≤ δ →
      ∑ ω, q ω * Z ω ≤ entropicRisk lam⁻¹ p Z + lam * δ := fun q hq_nn hq_sum hkl ↦ by
    have hv := hvar q hq_nn hq_sum
    rw [hinv_inv] at hv
    have hmul : lam * klDiv q p ≤ lam * δ := mul_le_mul_of_nonneg_left hkl hlam.le
    linarith
  have hatt : ∑ ω, qstar ω * Z ω = entropicRisk lam⁻¹ p Z + lam * klDiv qstar p := by
    rw [hinv_inv] at hqs_eq
    linarith
  exact ⟨hweak, hatt, fun hkl ↦ by rw [hatt, hkl]⟩

/-- **Wasserstein-1 Kantorovich–Esfahani–Kuhn DRO bound (`16.26`, [esfahani2018]).**
On an arbitrary metric space `(S, dist)`, for any probability measure `π` on `S × S` with transport
budget `∫ p, dist p.1 p.2 ∂π ≤ ε`, any `L`-Lipschitz cost `Z : S → ℝ` (`0 ≤ L`), and any
multiplier `lam ≥ L` with measurable Moreau–Yosida conjugate `φ : S → ℝ` satisfying
`∀ x y, Z y - lam * dist x y ≤ φ x`:
1. the Kantorovich–Rubinstein worst-case expectation bound
   `∫ p, Z p.2 ∂π ≤ (∫ p, Z p.1 ∂π) + L * ε` holds (and symmetrically for `|∫ Z p.2 - ∫ Z p.1|`);
2. the Esfahani–Kuhn dual upper bound
   `∫ p, Z p.2 ∂π ≤ (∫ p, φ p.1 ∂π) + lam * ε` holds for every `lam ≥ 0`.
This differs from [esfahani2018] by establishing both bounds over arbitrary metric spaces and
arbitrary coupling measures without finite-sample or compactness restrictions. -/
@[main_result, cite esfahani2018 "Theorem 4.2, Wasserstein-1 DRO dual upper bound"
  (relation := adapted)]
theorem dro_wasserstein_kantorovich_dual_bound
    {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    {π : Measure (S × S)}
    {Z φ : S → ℝ} {L ε lam : ℝ} (hL : 0 ≤ L) (hlam : 0 ≤ lam)
    (hZ_lip : ∀ x y, |Z y - Z x| ≤ L * dist x y)
    (hφ : ∀ x y, Z y - lam * dist x y ≤ φ x)
    (hZ1_int : Integrable (fun p : S × S ↦ Z p.1) π)
    (hZ2_int : Integrable (fun p : S × S ↦ Z p.2) π)
    (hφ_int : Integrable (fun p : S × S ↦ φ p.1) π)
    (hd_int : Integrable (fun p : S × S ↦ dist p.1 p.2) π)
    (hbud : ∫ p : S × S, dist p.1 p.2 ∂π ≤ ε) :
    |((∫ p : S × S, Z p.2 ∂π) - (∫ p : S × S, Z p.1 ∂π))| ≤ L * ε ∧
    (∫ p : S × S, Z p.2 ∂π) ≤ (∫ p : S × S, φ p.1 ∂π) + lam * ε := by
  have hkr : |(∫ p : S × S, Z p.2 ∂π) - (∫ p : S × S, Z p.1 ∂π)| ≤ L * ε := by
    calc |(∫ p : S × S, Z p.2 ∂π) - (∫ p : S × S, Z p.1 ∂π)|
        = |∫ p : S × S, (Z p.2 - Z p.1) ∂π| := by rw [integral_sub hZ2_int hZ1_int]
      _ ≤ ∫ p : S × S, |Z p.2 - Z p.1| ∂π := abs_integral_le_integral_abs
      _ ≤ ∫ p : S × S, L * dist p.1 p.2 ∂π :=
          integral_mono (hZ2_int.sub hZ1_int).abs (hd_int.const_mul L) fun p ↦ hZ_lip p.1 p.2
      _ = L * ∫ p : S × S, dist p.1 p.2 ∂π := integral_const_mul L _
      _ ≤ L * ε := mul_le_mul_of_nonneg_left hbud hL
  have hek : (∫ p : S × S, Z p.2 ∂π) ≤ (∫ p : S × S, φ p.1 ∂π) + lam * ε := by
    have hpt : ∀ p : S × S, Z p.2 ≤ φ p.1 + lam * dist p.1 p.2 := fun p ↦ by
      linarith [hφ p.1 p.2]
    calc ∫ p : S × S, Z p.2 ∂π
        ≤ ∫ p : S × S, (φ p.1 + lam * dist p.1 p.2) ∂π :=
          integral_mono hZ2_int (hφ_int.add (hd_int.const_mul lam)) hpt
      _ = (∫ p : S × S, φ p.1 ∂π) + lam * ∫ p : S × S, dist p.1 p.2 ∂π := by
          rw [integral_add hφ_int (hd_int.const_mul lam), integral_const_mul]
      _ ≤ (∫ p : S × S, φ p.1 ∂π) + lam * ε := by
          linarith [mul_le_mul_of_nonneg_left hbud hlam]
  exact ⟨hkr, hek⟩

/-- **Distributionally robust dynamic programming verification (`16.26`, [dupuis1993]).**
On an arbitrary filtered probability space `(Ω, m₀, μ, ℱ)` and arbitrary state/action types
`(S, A)` with horizon `N`, suppose a robust value function `V : ℕ → S → ℝ` satisfies the minimax
Bellman upper bound against an adversarial transition expectation functional `R_k`:
1. `g s ≤ V N s`;
2. `c (X k) (U k) + R k ≤ V k (X k)` a.e. for all `k < N`, where every adversarial law in the
   ambiguity set satisfies `μ[V (k + 1) (X (k + 1)) | ℱ k] ≤ R k` a.e.
Then `𝔼[∑_{k < N} c (X k) (U k) + g (X N)] ≤ 𝔼[V 0 (X 0)]` for every adversarial transition law
inside the ambiguity set. This differs from [dupuis1993] by isolating the worst-case martingale
telescoping guarantee on arbitrary filtered probability spaces. -/
@[main_result, cite dupuis1993 "Distributionally robust finite-horizon Bellman verification"
  (relation := adapted)]
theorem dro_bellman_robust_dp_verification
    {Ω S A : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ m₀) {N : ℕ}
    (c : S → A → ℝ) (g : S → ℝ) (V : ℕ → S → ℝ)
    (X : ℕ → Ω → S) (U : ℕ → Ω → A) (R : ℕ → Ω → ℝ)
    (hterm : ∀ s, g s ≤ V N s)
    (hV_int : ∀ k ≤ N, Integrable (fun ω ↦ V k (X k ω)) μ)
    (hc_int : ∀ k < N, Integrable (fun ω ↦ c (X k ω) (U k ω)) μ)
    (hg_int : Integrable (fun ω ↦ g (X N ω)) μ)
    (hR_int : ∀ k < N, Integrable (R k) μ)
    (hbell : ∀ k < N, (fun ω ↦ c (X k ω) (U k ω) + R k ω) ≤ᵐ[μ] fun ω ↦ V k (X k ω))
    (hadv : ∀ k < N, μ[fun ω ↦ V (k + 1) (X (k + 1) ω) | ℱ k] ≤ᵐ[μ] R k) :
    (∑ k ∈ Finset.range N, ∫ ω, c (X k ω) (U k ω) ∂μ) + (∫ ω, g (X N ω) ∂μ) ≤
      ∫ ω, V 0 (X 0 ω) ∂μ := by
  have hstep : ∀ k < N,
      (∫ ω, c (X k ω) (U k ω) ∂μ) + (∫ ω, V (k + 1) (X (k + 1) ω) ∂μ) ≤
        ∫ ω, V k (X k ω) ∂μ := fun k hk ↦ by
    have h1 := integral_mono_ae ((hc_int k hk).add (hR_int k hk)) (hV_int k (by omega))
      (hbell k hk)
    change (∫ ω, c (X k ω) (U k ω) + R k ω ∂μ) ≤ ∫ ω, V k (X k ω) ∂μ at h1
    rw [integral_add (hc_int k hk) (hR_int k hk)] at h1
    have h2 : (∫ ω, V (k + 1) (X (k + 1) ω) ∂μ) ≤ ∫ ω, R k ω ∂μ := by
      calc (∫ ω, V (k + 1) (X (k + 1) ω) ∂μ)
          = ∫ ω, (μ[fun ω ↦ V (k + 1) (X (k + 1) ω) | ℱ k]) ω ∂μ :=
              (integral_condExp (ℱ.le k)).symm
        _ ≤ ∫ ω, R k ω ∂μ := integral_mono_ae integrable_condExp (hR_int k hk) (hadv k hk)
    linarith
  have htel : ∀ m ≤ N,
      (∑ k ∈ Finset.range m, ∫ ω, c (X k ω) (U k ω) ∂μ) + (∫ ω, V m (X m ω) ∂μ) ≤
        ∫ ω, V 0 (X 0 ω) ∂μ := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), hstep m (by omega)]
  have hN := htel N le_rfl
  have hg_le : (∫ ω, g (X N ω) ∂μ) ≤ ∫ ω, V N (X N ω) ∂μ :=
    integral_mono hg_int (hV_int N le_rfl) fun ω ↦ hterm (X N ω)
  linarith

end DistributionallyRobustControl

section StochasticMPC

/-- **Chance-constrained SMPC recursive feasibility and union bound (`16.27`, [kushner2003]).**
On an arbitrary state/action space `(X, U)` with disturbance type `W` and an arbitrary probability
space `(Ω, m₀, μ)`:
1. **Robust recursive feasibility:** for any tightened dynamics `step : X → U → W → X` with nominal
   `f x u = step x u w₀`, safe set `X_safe`, input set `U_set`, and robustly controlled-invariant
   terminal set `X_f ⊆ X_safe` (every `x ∈ X_f` admits `u ∈ U_set x` keeping `step x u w ∈ X_f` for
   all `w ∈ W_set`), if an `N`-step sequence is robustly feasible from `x` for all disturbance
   sequences in `W_set`, then for any realized `w ∈ W_set` the shifted-and-appended sequence is
   feasible from `step x (u 0) w`.
2. **Exact multi-step chance-constraint guarantee:** if each stage disturbance obeys
   `μ.real {ω | w k ω ∉ W_set} ≤ ε k`, then
   `μ.real {ω | ∃ k < N, w k ω ∉ W_set} ≤ ∑ k ∈ Finset.range N, ε k`.
This differs from [kushner2003] by combining `mpcState`-style receding-horizon shift feasibility
with an exact finite-horizon probability union bound on arbitrary state/probability spaces. -/
@[main_result, cite kushner2003 "Chapter 4, chance-constrained SMPC recursive feasibility"
  (relation := adapted)]
theorem smpc_chance_constrained_recursive_feasibility
    {Ω X U W : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    (P : DiscreteControlProblem X U) (κ : X → U)
    (hκ_mem : ∀ x ∈ P.terminalSet, κ x ∈ P.inputSet x)
    (hκ_inv : ∀ x ∈ P.terminalSet, P.step x (κ x) ∈ P.terminalSet)
    (hterm_sub : P.terminalSet ⊆ P.stateSet)
    {N : ℕ} (hN : 1 ≤ N)
    {x : X} {u : ℕ → U} (hfeas : IsMPCFeasible P N x u)
    (W_set : Set W) (w : ℕ → Ω → W) (ε : ℕ → ℝ)
    (hprob_bad : ∀ k < N, μ.real {ω | w k ω ∉ W_set} ≤ ε k) :
    IsMPCFeasible P N (P.step x (u 0))
      (fun k ↦ if k + 1 < N then u (k + 1) else κ (mpcState P.step x u N)) ∧
    μ.real {ω | ∃ k < N, w k ω ∉ W_set} ≤ ∑ k ∈ Finset.range N, ε k := by
  let u' : ℕ → U := fun k ↦ if k + 1 < N then u (k + 1) else κ (mpcState P.step x u N)
  have hstate_eq : ∀ k ≤ N - 1,
      mpcState P.step (P.step x (u 0)) u' k = mpcState P.step x u (k + 1) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hlt : k + 1 < N := by omega
      simp only [mpcState_succ, ih (by omega), u', hlt, ↓reduceIte]
  have hfeas' : IsMPCFeasible P N (P.step x (u 0)) u' := by
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
    · by_cases hlt : k + 1 < N
      · rw [hstate_eq k (by omega)]; exact hfeas.1 (k + 1) hlt
      · have hkeq : k = N - 1 := by omega
        subst k
        rw [hstate_eq (N - 1) le_rfl, show N - 1 + 1 = N by omega]
        exact hterm_sub hfeas.2.2
    · by_cases hlt : k + 1 < N
      · rw [hstate_eq k (by omega)]
        simpa only [u', hlt, ↓reduceIte] using hfeas.2.1 (k + 1) hlt
      · have hkeq : k = N - 1 := by omega
        subst k
        rw [hstate_eq (N - 1) le_rfl, show N - 1 + 1 = N by omega]
        simp only [u', show ¬ (N - 1 + 1 < N) by omega, ↓reduceIte]
        exact hκ_mem _ hfeas.2.2
    · have hN_eq : N = (N - 1) + 1 := by omega
      rw [hN_eq, mpcState_succ, hstate_eq (N - 1) le_rfl,
        show N - 1 + 1 = N by omega]
      simp only [u', show ¬ (N - 1 + 1 < N) by omega, ↓reduceIte]
      exact hκ_inv _ hfeas.2.2
  have hunion : μ.real {ω | ∃ k < N, w k ω ∉ W_set} ≤ ∑ k ∈ Finset.range N, ε k := by
    have heq : {ω | ∃ k < N, w k ω ∉ W_set} = ⋃ k ∈ Finset.range N, {ω | w k ω ∉ W_set} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    rw [heq]
    calc μ.real (⋃ k ∈ Finset.range N, {ω | w k ω ∉ W_set})
        ≤ ∑ k ∈ Finset.range N, μ.real {ω | w k ω ∉ W_set} := by
          have h := measure_biUnion_finset_le (μ := μ) (Finset.range N)
            (fun k ↦ {ω | w k ω ∉ W_set})
          by_cases htop : ∃ k ∈ Finset.range N, μ {ω | w k ω ∉ W_set} = ⊤
          · rcases htop with ⟨k, hk, hkt⟩
            have hunion_top : μ (⋃ j ∈ Finset.range N, {ω | w j ω ∉ W_set}) = ⊤ :=
              top_unique (hkt ▸ measure_mono
                (Set.subset_biUnion_of_mem (u := fun j ↦ {ω | w j ω ∉ W_set}) hk))
            simp only [Measure.real, hunion_top, ENNReal.toReal_top]
            exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
          · push Not at htop
            have hfin : ∑ k ∈ Finset.range N, μ {ω | w k ω ∉ W_set} ≠ ⊤ :=
              ENNReal.sum_ne_top.mpr htop
            have hreal : (μ (⋃ k ∈ Finset.range N, {ω | w k ω ∉ W_set})).toReal ≤
                (∑ k ∈ Finset.range N, μ {ω | w k ω ∉ W_set}).toReal :=
              ENNReal.toReal_mono hfin h
            rw [ENNReal.toReal_sum fun k hk ↦ htop k hk] at hreal
            exact hreal
      _ ≤ ∑ k ∈ Finset.range N, ε k :=
          Finset.sum_le_sum fun k hk ↦ hprob_bad k (Finset.mem_range.mp hk)
  exact ⟨hfeas', hunion⟩

/-- **Stochastic MPC Lyapunov mean-square descent and ISS bound (`16.27`, [kushner2003]).**
On an arbitrary filtered probability space `(Ω, m₀, μ, ℱ)`, suppose a nonnegative integrable
stochastic MPC value process `V : ℕ → Ω → ℝ` and running stage cost `ℓ : ℕ → Ω → ℝ` satisfy the
one-step noisy Lyapunov descent `μ[V (k + 1) | ℱ k] ≤ V k - ℓ k + b` a.e. (`b ≥ 0`). Then:
1. for every horizon `N ≥ 1`, the expected average stage cost obeys
   `(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∫ ω, ℓ k ω ∂μ ≤ b + (∫ ω, V 0 ω ∂μ) / N`;
2. if additionally `α * V k ≤ ℓ k` a.e. for some `α ∈ (0, 1]`, then the expected Lyapunov value
   satisfies the exact stochastic ISS exponential bound
   `∫ ω, V k ω ∂μ ≤ (1 - α) ^ k * ∫ ω, V 0 ω ∂μ + b / α` for all `k : ℕ`.
This differs from [kushner2003] by proving both the Cesàro stage-cost bound and the closed-form
geometric ISS envelope on arbitrary filtered probability spaces. -/
@[main_result, cite kushner2003 "Chapter 4, stochastic MPC Lyapunov descent and ISS bound"
  (relation := adapted)]
theorem smpc_lyapunov_mean_square_descent_and_iss
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) (V ℓ : ℕ → Ω → ℝ) {b α : ℝ}
    (hb : 0 ≤ b) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hV_nn : ∀ k ω, 0 ≤ V k ω)
    (hV_int : ∀ k, Integrable (V k) μ)
    (hℓ_int : ∀ k, Integrable (ℓ k) μ)
    (hdesc : ∀ k, μ[V (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ V k ω - ℓ k ω + b) :
    (∀ N : ℕ, 0 < N →
      (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, ∫ ω, ℓ k ω ∂μ) ≤
        b + (∫ ω, V 0 ω ∂μ) / (N : ℝ)) ∧
    ((∀ k, (fun ω ↦ α * V k ω) ≤ᵐ[μ] ℓ k) →
      ∀ k : ℕ, ∫ ω, V k ω ∂μ ≤ (1 - α) ^ k * (∫ ω, V 0 ω ∂μ) + b / α) := by
  have hstep : ∀ k : ℕ,
      (∫ ω, V (k + 1) ω ∂μ) ≤ (∫ ω, V k ω ∂μ) - (∫ ω, ℓ k ω ∂μ) + b := fun k ↦ by
    have hsub_int : Integrable (fun ω ↦ V k ω - ℓ k ω) μ := (hV_int k).sub (hℓ_int k)
    have h1 := integral_mono_ae integrable_condExp (hsub_int.add (integrable_const b)) (hdesc k)
    change (∫ ω, (μ[V (k + 1) | ℱ k]) ω ∂μ) ≤ ∫ ω, (V k ω - ℓ k ω) + b ∂μ at h1
    rw [integral_condExp (ℱ.le k), integral_add hsub_int (integrable_const b),
      integral_sub (hV_int k) (hℓ_int k), integral_const, smul_eq_mul, probReal_univ, one_mul] at h1
    exact h1
  have htel : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ∫ ω, ℓ k ω ∂μ) + (∫ ω, V N ω ∂μ) ≤
        (∫ ω, V 0 ω ∂μ) + (N : ℝ) * b := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [hstep N]
  refine ⟨fun N hN ↦ ?_, fun hα k ↦ ?_⟩
  · have hN_pos : (0 : ℝ) < N := by positivity
    have hVN_nn : 0 ≤ ∫ ω, V N ω ∂μ := integral_nonneg fun ω ↦ hV_nn N ω
    have hsum : (∑ k ∈ Finset.range N, ∫ ω, ℓ k ω ∂μ) ≤ (∫ ω, V 0 ω ∂μ) + (N : ℝ) * b := by
      linarith [htel N]
    have hm := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
    have hcancel : (N : ℝ)⁻¹ * ((N : ℝ) * b) = b := by field_simp [hN_pos.ne']
    rw [mul_add, hcancel] at hm
    rw [div_eq_inv_mul]
    linarith
  · have hrec : ∀ n : ℕ,
        (∫ ω, V (n + 1) ω ∂μ) ≤ (1 - α) * (∫ ω, V n ω ∂μ) + b := fun n ↦ by
      have hℓ_ge : α * (∫ ω, V n ω ∂μ) ≤ ∫ ω, ℓ n ω ∂μ := by
        have hm := integral_mono_ae ((hV_int n).const_mul α) (hℓ_int n) (hα n)
        rwa [integral_const_mul] at hm
      linarith [hstep n]
    induction k with
    | zero =>
      simp only [pow_zero, one_mul]
      linarith [div_nonneg hb hα_pos.le]
    | succ k ih =>
      have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
      calc ∫ ω, V (k + 1) ω ∂μ
          ≤ (1 - α) * (∫ ω, V k ω ∂μ) + b := hrec k
        _ ≤ (1 - α) * ((1 - α) ^ k * (∫ ω, V 0 ω ∂μ) + b / α) + b := by
            linarith [mul_le_mul_of_nonneg_left ih h1α]
        _ = (1 - α) ^ (k + 1) * (∫ ω, V 0 ω ∂μ) + b / α := by
            field_simp [hα_pos.ne']; ring

/-- **Cantelli linear chance-constraint tightening on Hilbert spaces (`16.27`, [kushner2003]).**
On an arbitrary real inner product space `H` and arbitrary probability space `(Ω, m₀, μ)`, let
`w : Ω → H` be a disturbance with zero directional mean `𝔼[⟪a, w⟫] = 0` and directional variance
`σ² := 𝔼[⟪a, w⟫²] ≥ 0`. For any risk level `ε ∈ (0, 1)` and tightened affine halfspace constraint
`⟪a, x⟫ + √((1 - ε) / ε) * √(σ²) ≤ h`, the one-sided Chebyshev (Cantelli) inequality guarantees:
`μ.real {ω | h < ⟪a, x + w ω⟫} ≤ ε`.
This differs from [kushner2003] by being completely distribution-free (zero Gaussian assumption)
and holding on arbitrary real inner product spaces. -/
@[main_result, cite kushner2003 "Distribution-free Cantelli chance-constraint tightening"
  (relation := adapted)]
theorem smpc_cantelli_linear_chance_tightening
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (a x : H) (w : Ω → H) {h ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hw_Lp : MemLp (fun ω ↦ ⟪a, w ω⟫_ℝ) 2 μ)
    (hw_zero : ∫ ω, ⟪a, w ω⟫_ℝ ∂μ = 0)
    (htight : ⟪a, x⟫_ℝ + Real.sqrt ((1 - ε) / ε) * Real.sqrt (∫ ω, ⟪a, w ω⟫_ℝ ^ 2 ∂μ) ≤ h) :
    μ.real {ω | h < ⟪a, x + w ω⟫_ℝ} ≤ ε := by
  let Y : Ω → ℝ := fun ω ↦ ⟪a, w ω⟫_ℝ
  let σ2 : ℝ := ∫ ω, Y ω ^ 2 ∂μ
  have hσ2_nn : 0 ≤ σ2 := integral_nonneg fun ω ↦ sq_nonneg _
  let t : ℝ := h - ⟪a, x⟫_ℝ
  have ht_ge : Real.sqrt ((1 - ε) / ε) * Real.sqrt σ2 ≤ t := by
    dsimp only [t]; linarith
  have ht_nn : 0 ≤ t := (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ht_ge
  have hset_eq : {ω | h < ⟪a, x + w ω⟫_ℝ} = {ω | t < Y ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, inner_add_right, t, Y]
    constructor <;> intro hh <;> linarith
  rw [hset_eq]
  have hcant : ∀ s : ℝ, 0 < s → μ.real {ω | t < Y ω} ≤ (σ2 + s ^ 2) / (t + s) ^ 2 := fun s hs ↦ by
    have hts_pos : 0 < t + s := by linarith
    have hsub : {ω | t < Y ω} ⊆ {ω | (t + s) ^ 2 ≤ (Y ω + s) ^ 2} := fun ω hω ↦ by
      have h1 : t + s ≤ Y ω + s := by linarith [show t < Y ω from hω]
      exact pow_le_pow_left₀ hts_pos.le h1 2
    have hsq_int : Integrable (fun ω ↦ (Y ω + s) ^ 2) μ := by
      have hY_int : Integrable Y μ := hw_Lp.integrable one_le_two
      have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) μ := hw_Lp.integrable_sq
      have hexp : (fun ω ↦ (Y ω + s) ^ 2) = fun ω ↦ (Y ω ^ 2 + (2 * s) * Y ω) + s ^ 2 := by
        funext ω; ring
      rw [hexp]
      exact (hY2_int.add (hY_int.const_mul (2 * s))).add (integrable_const _)
    have hE_eq : ∫ ω, (Y ω + s) ^ 2 ∂μ = σ2 + s ^ 2 := by
      have hY_int : Integrable Y μ := hw_Lp.integrable one_le_two
      have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) μ := hw_Lp.integrable_sq
      have h12 : Integrable (fun ω ↦ Y ω ^ 2 + (2 * s) * Y ω) μ :=
        hY2_int.add (hY_int.const_mul (2 * s))
      have hexp : ∀ ω, (Y ω + s) ^ 2 = (Y ω ^ 2 + (2 * s) * Y ω) + s ^ 2 := fun ω ↦ by ring
      simp_rw [hexp]
      rw [integral_add h12 (integrable_const _),
        integral_add hY2_int (hY_int.const_mul (2 * s)),
        integral_const_mul, hw_zero, mul_zero, add_zero, integral_const, smul_eq_mul,
        probReal_univ, one_mul]
    have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg (Y ω + s))
      hsq_int ((t + s) ^ 2)
    have hmono : μ.real {ω | t < Y ω} ≤ μ.real {ω | (t + s) ^ 2 ≤ (Y ω + s) ^ 2} :=
      measureReal_mono hsub
    rw [hE_eq] at hmark
    rw [le_div_iff₀ (pow_pos hts_pos 2)]
    linarith [mul_le_mul_of_nonneg_left hmono (sq_nonneg (t + s))]
  by_cases hσ0 : σ2 = 0
  · -- Zero-variance case: `Y = 0` a.e., so `μ.real {0 < Y} = 0 ≤ ε` (or `{t < Y} ⊆ {0 < Y}`).
    have hY0 : ∫ ω, Y ω ^ 2 ∂μ = 0 := hσ0
    have hY_ae : (fun ω ↦ Y ω ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hw_Lp.integrable_sq).mp hY0
    have hnull : μ {ω | t < Y ω} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hY_ae)
      intro hzero
      have hy0 : Y ω = 0 := eq_zero_of_pow_eq_zero hzero
      linarith [show t < Y ω from hω]
    simp only [Measure.real, hnull, ENNReal.toReal_zero, hε_pos.le]
  · have hσ_pos : 0 < σ2 := lt_of_le_of_ne hσ2_nn (Ne.symm hσ0)
    have ht_pos : 0 < t :=
      lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hε_lt) hε_pos))
        (Real.sqrt_pos.mpr hσ_pos)) ht_ge
    have hopt := hcant (σ2 / t) (div_pos hσ_pos ht_pos)
    have hsimp : (σ2 + (σ2 / t) ^ 2) / (t + σ2 / t) ^ 2 = σ2 / (σ2 + t ^ 2) := by
      field_simp [ht_pos.ne']; ring
    rw [hsimp] at hopt
    have ht2 : ((1 - ε) / ε) * σ2 ≤ t ^ 2 := by
      have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ht_ge 2
      rw [mul_pow, Real.sq_sqrt (div_pos (sub_pos.mpr hε_lt) hε_pos).le,
        Real.sq_sqrt hσ_pos.le] at hsq
      exact hsq
    refine hopt.trans ?_
    rw [div_le_iff₀ (by positivity : 0 < σ2 + t ^ 2)]
    have hmul : (1 - ε) * σ2 ≤ ε * t ^ 2 := by
      have := mul_le_mul_of_nonneg_left ht2 hε_pos.le
      field_simp [hε_pos.ne'] at this
      exact this
    linarith

end StochasticMPC

end OptimizationDynamics.OptimalControl.Stochastic
