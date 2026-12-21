/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.BanditAndDelayedGames
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Game.CorrelatedEquilibrium
import OptimizationDynamics.Convergence.Game.GeneralFTRL
import OptimizationDynamics.Convergence.OnlineLearning.Exp3

/-!
# Convergence of Bandit and Delayed Feedback Learning (`11.24`–`11.25`)

This module proves finite-horizon regret and coarse correlated equilibrium convergence rates for:
* `11.24` Bandit feedback (`EXP3` tuned `O(B √(T K log K))` expected regret for arbitrary
  offset-bounded losses `[a, a + B]`, and multi-player uncoupled bandit `O(√(K_max log K_max / T))`
  coarse correlated equilibrium).
* `11.25` Delayed observations (`[quanrud2015]`) on arbitrary real normed spaces `E`, convex
  strategy sets `K ⊆ E`, `c`-strongly convex exact mirror maps `M`, and arbitrary time-varying
  delays `d : ℕ → ℕ` (`O(G √(D (T + ∑ d_s) / c))` regret, constant-delay `O(G √((τ + 1) D T / c))`
  specialization, and multi-player delayed FTRL `O(√((τ + 1) log K_max / T))` CCE convergence).
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.Game

section BanditConvergence

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Tuned `O(B √(T K log K))` EXP3 expected regret for bounded adversarial losses (`11.24`).**
For any finite arm set `|I| ≥ 2`, horizon `T > 0`, arbitrary offset `a : ℝ`, and loss scale
`B > 0` with `ℓ h j ∈ [a, a + B]`, tuning `η = √(2 log |I| / (T |I|))` guarantees expected regret
at most `B * √(2 T |I| log |I|)` ([auer2002], [bubeck2012]).

This differs from [bubeck2012] by extending `exp3_expected_regret_le` from `[0, 1]` to arbitrary
offset-bounded losses `[a, a + B]` and proving the optimal `√(2 T |I| log |I|)` square-root rate.
-/
@[main_result,
  cite bubeck2012 "Theorem 3.1 (Tuned O(sqrt(T K log K)) EXP3 bound)" (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)]
theorem exp3_bounded_sqrt_expected_regret_le (hI : 1 < Fintype.card I)
    {a B : ℝ} (hB : 0 < B) {ℓ : List I → I → ℝ}
    (hℓ : ∀ h j, ℓ h j ∈ Set.Icc a (a + B)) {T : ℕ} (hT : 0 < T) (i : I) :
    let η := Real.sqrt (2 * Real.log (Fintype.card I) / ((T : ℝ) * Fintype.card I))
    scaledExp3ExpectedRegretFrom η a B ℓ i T [] ≤
      B * Real.sqrt (2 * (T : ℝ) * Fintype.card I * Real.log (Fintype.card I)) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (zero_lt_one.trans hI)
  intro η
  have hlog : 0 < Real.log (Fintype.card I : ℝ) := Real.log_pos (by exact_mod_cast hI)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hIpos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hbase := exp3_expected_regret_le hη (scaledBanditLoss_mem_unit hB hℓ) T i
  rw [scaledExp3ExpectedRegretFrom_eq η a B hB.ne']
  refine mul_le_mul_of_nonneg_left (hbase.trans_eq ?_) hB.le
  have hη_sq : η ^ 2 = 2 * Real.log (Fintype.card I) / ((T : ℝ) * Fintype.card I) :=
    Real.sq_sqrt (by positivity)
  have h1 : 0 ≤ Real.log (Fintype.card I) / η + η * T * Fintype.card I / 2 := by positivity
  have h2 : 0 ≤ Real.sqrt (2 * (T : ℝ) * Fintype.card I * Real.log (Fintype.card I)) := by
    positivity
  have hsq :
      (Real.log (Fintype.card I) / η + η * T * Fintype.card I / 2) ^ 2 =
        (Real.sqrt (2 * (T : ℝ) * Fintype.card I * Real.log (Fintype.card I))) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    rw [hη_sq]
    field_simp
    ring
  nlinarith [sq_nonneg ((Real.log (Fintype.card I) / η + η * T * Fintype.card I / 2) -
    Real.sqrt (2 * (T : ℝ) * Fintype.card I * Real.log (Fintype.card I)))]

/-- **Multi-player bandit learning converges at `O(√(K_max log K_max / T))` to CCE (`11.24`).**
In any finite `ι`-player normal-form game, if a sequence of mixed product distributions `(x t)`
achieves per-player external regret at most `C * √(|A i| log |A i| T)` against expected loss
vectors, then the time-averaged joint profile is an `(C * √(K_max log K_max / T))`-coarse
correlated equilibrium, where `|A i| ≤ K_max` ([auer2002], [bubeck2012]).

This differs from [auer2002] by passing from per-player `√(|A i| log |A i| T)` bandit regret
to a finite-sample `IsApproxCoarseCorrelatedEquilibrium` guarantee. -/
@[main_result,
  cite auer2002 "Bandit regret to coarse correlated equilibrium" (relation := adapted),
  convergence (problem := finiteNormalForm) (algorithm := bandit) (mode := ergodic)]
theorem multiPlayerBandit_approx_coarse_correlated_equilibrium
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (ℓ : ι → (∀ j, A j) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (x : ℕ → ∀ i, A i → ℝ) (hx : ∀ t i, x t i ∈ simplex (A i))
    (Kmax : ℕ) (hKmax : 1 ≤ Kmax) (hK : ∀ i, Fintype.card (A i) ≤ Kmax)
    (hreg : ∀ i (T : ℕ) (b : A i),
      ∑ t ∈ range T, (expectedLoss ℓ i (x t) - lossVector ℓ i (x t) b) ≤
        C * Real.sqrt ((Fintype.card (A i) : ℝ) * Real.log (Fintype.card (A i)) * T))
    {T : ℕ} (hT : 0 < T) :
    IsApproxCoarseCorrelatedEquilibrium ℓ
      (C * Real.sqrt ((Kmax : ℝ) * Real.log Kmax / T))
      (averageDistribution (fun t ↦ productDistribution (x t)) T) := by
  have hprod : ∀ t, productDistribution (x t) ∈ simplex (∀ j, A j) :=
    fun t ↦ productDistribution_mem (hx t)
  rw [isApproxCoarseCorrelatedEquilibrium_averageDistribution_iff hprod hT]
  intro i b
  have hcongr : ∑ t ∈ range T, ∑ a, productDistribution (x t) a *
        (ℓ i a - ℓ i (deviate a i b)) =
      ∑ t ∈ range T, (expectedLoss ℓ i (x t) - lossVector ℓ i (x t) b) := by
    refine sum_congr rfl fun t _ ↦ ?_
    simp only [mul_sub, sum_sub_distrib, sum_productDistribution_mul]
    have hdev := sum_productDistribution_mul_deviate (ℓ := ℓ) (x t) i (fun _ ↦ b)
    rw [hdev, ← sum_mul, sum_eq_one_of_mem_simplex (hx t i), one_mul]
  rw [hcongr]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hK1 : (1 : ℝ) ≤ Kmax := by exact_mod_cast hKmax
  have hlogK : 0 ≤ Real.log (Kmax : ℝ) := Real.log_nonneg hK1
  have hAi_pos : (0 : ℝ) < Fintype.card (A i) := by
    by_contra hle
    push Not at hle
    have hcard0 : Fintype.card (A i) = 0 := Nat.eq_zero_of_le_zero (by
      exact_mod_cast (by linarith : (Fintype.card (A i) : ℝ) ≤ 0))
    have : IsEmpty (A i) := Fintype.card_eq_zero_iff.mp hcard0
    exact IsEmpty.false b
  have hAi1 : (1 : ℝ) ≤ Fintype.card (A i) := by
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hAi_pos : 0 < Fintype.card (A i))
  have hle_K : (Fintype.card (A i) : ℝ) * Real.log (Fintype.card (A i)) * T ≤
      (Kmax : ℝ) * Real.log Kmax * T := by
    have hcard : (Fintype.card (A i) : ℝ) ≤ Kmax := by exact_mod_cast hK i
    have hlog : Real.log (Fintype.card (A i)) ≤ Real.log Kmax :=
      Real.log_le_log hAi_pos hcard
    have hlog_nn : 0 ≤ Real.log (Fintype.card (A i) : ℝ) := Real.log_nonneg hAi1
    have hprod_le : (Fintype.card (A i) : ℝ) * Real.log (Fintype.card (A i)) ≤
        (Kmax : ℝ) * Real.log Kmax :=
      mul_le_mul hcard hlog hlog_nn (by positivity)
    exact mul_le_mul_of_nonneg_right hprod_le hTpos.le
  have hsqrt_le :
      C * Real.sqrt ((Fintype.card (A i) : ℝ) * Real.log (Fintype.card (A i)) * T) ≤
        (C * Real.sqrt ((Kmax : ℝ) * Real.log Kmax / T)) * T := by
    have hs1 : Real.sqrt ((Fintype.card (A i) : ℝ) * Real.log (Fintype.card (A i)) * T) ≤
        Real.sqrt ((Kmax : ℝ) * Real.log Kmax * T) := Real.sqrt_le_sqrt hle_K
    have hs2 : Real.sqrt ((Kmax : ℝ) * Real.log Kmax * T) =
        Real.sqrt ((Kmax : ℝ) * Real.log Kmax / T) * T := by
      calc Real.sqrt ((Kmax : ℝ) * Real.log Kmax * T)
          = Real.sqrt (((Kmax : ℝ) * Real.log Kmax / T) * T ^ 2) := by
              congr 1; field_simp [hTpos.ne']
        _ = Real.sqrt ((Kmax : ℝ) * Real.log Kmax / T) * Real.sqrt (T ^ 2) :=
              Real.sqrt_mul (by positivity) _
        _ = Real.sqrt ((Kmax : ℝ) * Real.log Kmax / T) * T := by rw [Real.sqrt_sq hTpos.le]
    calc C * Real.sqrt ((Fintype.card (A i) : ℝ) * Real.log (Fintype.card (A i)) * T)
        ≤ C * Real.sqrt ((Kmax : ℝ) * Real.log Kmax * T) := mul_le_mul_of_nonneg_left hs1 hC
      _ = (C * Real.sqrt ((Kmax : ℝ) * Real.log Kmax / T)) * T := by rw [hs2]; ring
  exact (hreg i T b).trans hsqrt_le

end BanditConvergence

section DelayedConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- **Fixed-step Banach-space regret bound under arbitrary time-varying delays (`11.25`).** For
any `c`-strongly convex mirror map `M` on `K ⊆ E`, convex losses `f_t` with subgradients
`‖g_t‖ ≤ G`, and arbitrary delay sequence `d : ℕ → ℕ`, delayed linearized FTRL satisfies
`∑_{t < T} (f_t(x_t) - f_t(u)) ≤ F(u, y₀) / η + η G² / (2 c) * (T + ∑_{s < T} d_s)`
([quanrud2015], Lemma 2.1). -/
@[main_result,
  cite quanrud2015 "Lemma 2.1 (Delayed online gradient descent / FTRL)" (relation := generalizes),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem delayedFTRL_adversarial_delay_regret_le {M : MirrorMapOn E K} {c G η : ℝ}
    (hM : IsQuadraticFenchelCoupling M c) (hc : 0 < c) (hG : 0 ≤ G) (hη : 0 < η)
    (y₀ : StrongDual ℝ E) (f : ℕ → E → ℝ) (g : ℕ → StrongDual ℝ E) (d : ℕ → ℕ)
    (T : ℕ) {u : E} (hu : u ∈ K)
    (hsub : ∀ t < T, f t (delayedFTRL M y₀ g d η t) - f t u ≤
      g t (delayedFTRL M y₀ g d η t - u))
    (hg : ∀ t < T, ‖g t‖ ≤ G) :
    ∑ t ∈ range T, (f t (delayedFTRL M y₀ g d η t) - f t u) ≤
      M.fenchelCoupling u y₀ / η + η * G ^ 2 / (2 * c) * ((T : ℝ) + ∑ s ∈ range T, (d s : ℝ)) := by
  let x := delayedFTRL M y₀ g d η
  let z := fun t ↦ linearizedFTRL M y₀ (fun k ↦ η • g k) t
  have hsub_sum : ∑ t ∈ range T, (f t (x t) - f t u) ≤ ∑ t ∈ range T, g t (x t - u) :=
    sum_le_sum fun t ht ↦ hsub t (mem_range.mp ht)
  have hsplit : ∑ t ∈ range T, g t (x t - u) =
      ∑ t ∈ range T, g t (z t - u) + ∑ t ∈ range T, g t (x t - z t) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [← map_add]
    congr 1
    abel
  have hbase := linearizedFTRL_regret_le hM hc hη y₀ g T hu
  have hnorm_sum : ∑ t ∈ range T, ‖g t‖ ^ 2 ≤ (T : ℝ) * G ^ 2 := by
    calc ∑ t ∈ range T, ‖g t‖ ^ 2
        ≤ ∑ _t ∈ range T, G ^ 2 := sum_le_sum fun t ht ↦
          pow_le_pow_left₀ (norm_nonneg _) (hg t (mem_range.mp ht)) 2
      _ = (T : ℝ) * G ^ 2 := by simp [nsmul_eq_mul]
  have hdrift_sum : ∑ t ∈ range T, g t (x t - z t) ≤
      η * G ^ 2 / (2 * c) * ∑ s ∈ range T, (d s : ℝ) := by
    have hterm : ∀ t ∈ range T, g t (x t - z t) ≤
        (η * G ^ 2 / (2 * c)) * (((range t).filter (fun s ↦ t ≤ s + d s)).card : ℝ) := by
      intro t ht
      have hgt : ‖g t‖ ≤ G := hg t (mem_range.mp ht)
      have hop : g t (x t - z t) ≤ ‖g t‖ * ‖x t - z t‖ :=
        (le_abs_self _).trans ((g t).le_opNorm _)
      have hnd := delayedFTRL_norm_drift_le hM hc y₀ g d hη t
      have hsum_G : ∑ s ∈ (range t).filter (fun s ↦ t ≤ s + d s), ‖g s‖ ≤
          (((range t).filter (fun s ↦ t ≤ s + d s)).card : ℝ) * G := by
        calc ∑ s ∈ (range t).filter (fun s ↦ t ≤ s + d s), ‖g s‖
            ≤ ∑ _s ∈ (range t).filter (fun s ↦ t ≤ s + d s), G :=
              sum_le_sum fun s hs ↦ hg s ((mem_range.mp (mem_filter.mp hs).1).trans
                (mem_range.mp ht))
          _ = (((range t).filter (fun s ↦ t ≤ s + d s)).card : ℝ) * G := by
              simp [nsmul_eq_mul]
      calc g t (x t - z t) ≤ ‖g t‖ * ‖x t - z t‖ := hop
        _ ≤ G * ((η / (2 * c)) * ∑ s ∈ (range t).filter (fun s ↦ t ≤ s + d s), ‖g s‖) :=
            mul_le_mul hgt hnd (norm_nonneg _) hG
        _ ≤ G * ((η / (2 * c)) * ((((range t).filter (fun s ↦ t ≤ s + d s)).card : ℝ) * G)) := by
            gcongr
        _ = (η * G ^ 2 / (2 * c)) * (((range t).filter (fun s ↦ t ≤ s + d s)).card : ℝ) := by
            ring
    calc ∑ t ∈ range T, g t (x t - z t)
        ≤ ∑ t ∈ range T,
            (η * G ^ 2 / (2 * c)) * (((range t).filter (fun s ↦ t ≤ s + d s)).card : ℝ) :=
          sum_le_sum hterm
      _ = (η * G ^ 2 / (2 * c)) *
            ∑ t ∈ range T, (((range t).filter (fun s ↦ t ≤ s + d s)).card : ℝ) := by
          rw [← mul_sum]
      _ ≤ (η * G ^ 2 / (2 * c)) * ∑ s ∈ range T, (d s : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast sum_filter_delay_card_le d T
  calc ∑ t ∈ range T, (f t (x t) - f t u)
      ≤ ∑ t ∈ range T, g t (z t - u) + ∑ t ∈ range T, g t (x t - z t) := by
        rw [← hsplit]; exact hsub_sum
    _ ≤ (M.fenchelCoupling u y₀ / η + η / (2 * c) * ∑ t ∈ range T, ‖g t‖ ^ 2) +
          η * G ^ 2 / (2 * c) * ∑ s ∈ range T, (d s : ℝ) := add_le_add hbase hdrift_sum
    _ ≤ (M.fenchelCoupling u y₀ / η + η / (2 * c) * ((T : ℝ) * G ^ 2)) +
          η * G ^ 2 / (2 * c) * ∑ s ∈ range T, (d s : ℝ) := by
        gcongr
    _ = M.fenchelCoupling u y₀ / η +
          η * G ^ 2 / (2 * c) * ((T : ℝ) + ∑ s ∈ range T, (d s : ℝ)) := by ring

/-- **Tuned `O(G √(D (T + ∑ d_s) / c))` regret for adversarial delayed FTRL (`11.25`).** On any
real normed space `E`, convex `K ⊆ E`, `c`-strongly convex mirror map `M`, and arbitrary delay
sequence `d : ℕ → ℕ`, tuning `η = √(2 c D / (G² (T + ∑_{s < T} d_s)))` gives cumulative regret
at most `G * √(2 D (T + ∑_{s < T} d_s) / c)` ([quanrud2015], Theorem 2.1). -/
@[main_result,
  cite quanrud2015 "Theorem 2.1 (Tuned delayed online learning regret)" (relation := generalizes),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem delayedFTRL_adversarial_delay_sqrt_regret_le {M : MirrorMapOn E K} {c D G : ℝ}
    (hM : IsQuadraticFenchelCoupling M c) (hc : 0 < c) (hD : 0 < D) (hG : 0 < G)
    (y₀ : StrongDual ℝ E) (f : ℕ → E → ℝ) (g : ℕ → StrongDual ℝ E) (d : ℕ → ℕ)
    {T : ℕ} (hT : 0 < T) {u : E} (hu : u ∈ K)
    (hsub : ∀ t < T, f t (delayedFTRL M y₀ g d
        (Real.sqrt (2 * c * D / (G ^ 2 * ((T : ℝ) + ∑ s ∈ range T, (d s : ℝ))))) t) - f t u ≤
      g t (delayedFTRL M y₀ g d
        (Real.sqrt (2 * c * D / (G ^ 2 * ((T : ℝ) + ∑ s ∈ range T, (d s : ℝ))))) t - u))
    (hg : ∀ t < T, ‖g t‖ ≤ G) (hbound : M.fenchelCoupling u y₀ ≤ D) :
    let η := Real.sqrt (2 * c * D / (G ^ 2 * ((T : ℝ) + ∑ s ∈ range T, (d s : ℝ))))
    ∑ t ∈ range T, (f t (delayedFTRL M y₀ g d η t) - f t u) ≤
      G * Real.sqrt (2 * D * ((T : ℝ) + ∑ s ∈ range T, (d s : ℝ)) / c) := by
  intro η
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hSpos : 0 < (T : ℝ) + ∑ s ∈ range T, (d s : ℝ) := by positivity
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hreg := delayedFTRL_adversarial_delay_regret_le hM hc hG.le hη y₀ f g d T hu hsub hg
  have hD_div : M.fenchelCoupling u y₀ / η ≤ D / η := div_le_div_of_nonneg_right hbound hη.le
  have hcomb :
      D / η + η * G ^ 2 / (2 * c) * ((T : ℝ) + ∑ s ∈ range T, (d s : ℝ)) =
        G * Real.sqrt (2 * D * ((T : ℝ) + ∑ s ∈ range T, (d s : ℝ)) / c) := by
    have hη_sq : η ^ 2 = 2 * c * D / (G ^ 2 * ((T : ℝ) + ∑ s ∈ range T, (d s : ℝ))) :=
      Real.sq_sqrt (by positivity)
    have hsq :
        (D / η + η * G ^ 2 / (2 * c) * ((T : ℝ) + ∑ s ∈ range T, (d s : ℝ))) ^ 2 =
          (G * Real.sqrt (2 * D * ((T : ℝ) + ∑ s ∈ range T, (d s : ℝ)) / c)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
      rw [hη_sq]
      field_simp
      ring
    have h1 : 0 ≤ D / η + η * G ^ 2 / (2 * c) * ((T : ℝ) + ∑ s ∈ range T, (d s : ℝ)) := by
      positivity
    have h2 : 0 ≤ G * Real.sqrt (2 * D * ((T : ℝ) + ∑ s ∈ range T, (d s : ℝ)) / c) := by
      positivity
    nlinarith [sq_nonneg
      ((D / η + η * G ^ 2 / (2 * c) * ((T : ℝ) + ∑ s ∈ range T, (d s : ℝ))) -
        G * Real.sqrt (2 * D * ((T : ℝ) + ∑ s ∈ range T, (d s : ℝ)) / c))]
  exact hreg.trans ((add_le_add hD_div le_rfl).trans_eq hcomb)

/-- **Constant-delay `O(G √((τ + 1) D T / c))` Banach-space FTRL regret bound (`11.25`).**
Specializing `delayedFTRL_adversarial_delay_sqrt_regret_le` to a constant feedback delay `τ : ℕ`
gives `∑_{t < T} (f_t(x_t) - f_t(u)) ≤ G * √(2 D (τ + 1) T / c)` ([quanrud2015]).

This differs from [quanrud2015] by specializing arbitrary time-varying delayed mirror-map
regret on normed spaces to constant integer feedback delays `τ`. -/
@[main_result,
  cite quanrud2015 "Corollary 2.2 (Constant-delay O(sqrt((tau+1)T)) regret)" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem constDelayedFTRL_sqrt_regret_le {M : MirrorMapOn E K} {c D G : ℝ}
    (hM : IsQuadraticFenchelCoupling M c) (hc : 0 < c) (hD : 0 < D) (hG : 0 < G)
    (y₀ : StrongDual ℝ E) (f : ℕ → E → ℝ) (g : ℕ → StrongDual ℝ E) (τ : ℕ)
    {T : ℕ} (hT : 0 < T) {u : E} (hu : u ∈ K)
    (hsub : ∀ t < T, f t (constDelayedFTRL M y₀ g τ
        (Real.sqrt (2 * c * D / (G ^ 2 * (((τ : ℝ) + 1) * T)))) t) - f t u ≤
      g t (constDelayedFTRL M y₀ g τ
        (Real.sqrt (2 * c * D / (G ^ 2 * (((τ : ℝ) + 1) * T)))) t - u))
    (hg : ∀ t < T, ‖g t‖ ≤ G) (hbound : M.fenchelCoupling u y₀ ≤ D) :
    let η := Real.sqrt (2 * c * D / (G ^ 2 * (((τ : ℝ) + 1) * T)))
    ∑ t ∈ range T, (f t (constDelayedFTRL M y₀ g τ η t) - f t u) ≤
      G * Real.sqrt (2 * D * ((τ : ℝ) + 1) * T / c) := by
  have hsum_d : ((T : ℝ) + ∑ _s ∈ range T, (τ : ℝ)) = ((τ : ℝ) + 1) * T := by
    simp only [sum_const, card_range, nsmul_eq_mul]
    ring
  have hgen := delayedFTRL_adversarial_delay_sqrt_regret_le hM hc hD hG y₀ f g (fun _ ↦ τ) hT hu
    (fun t ht ↦ by simpa only [constDelayedFTRL, hsum_d] using hsub t ht) hg hbound
  simpa only [constDelayedFTRL, hsum_d, mul_assoc] using hgen

/-- **Multi-player delayed FTRL converges at `O(G √(D (τ + 1) / (c T)))` to CCE (`11.25`).**
In any finite `ι`-player normal-form game, if every player `i` plays constant-delay `τ`
linearized FTRL with any `c`-strongly convex mirror map `M i` on `simplex (A i)` against
loss functionals `g i t` bounded by `‖g i t‖ ≤ G` and Fenchel bound `F_i(e_b, y₀ i) ≤ D`, then
the empirical average joint product distribution is an `(G * √(2 D (τ + 1) / (c T)))`-coarse
correlated equilibrium ([quanrud2015]).

This differs from [quanrud2015] by operating on arbitrary strongly convex simplex mirror maps
`M i : MirrorMapOn (A i → ℝ) (simplex (A i))` and directly deducing `O(√((τ + 1) / T))` CCE
convergence. -/
@[main_result,
  cite quanrud2015 "Multi-player delayed FTRL to CCE" (relation := adapted),
  convergence (problem := finiteNormalForm) (algorithm := followTheRegularizedLeader)
    (mode := ergodic)]
theorem delayedFTRL_approx_coarse_correlated_equilibrium
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (ℓ : ι → (∀ j, A j) → ℝ)
    (M : ∀ i, MirrorMapOn (A i → ℝ) (simplex (A i))) {c D G : ℝ}
    (hM : ∀ i, IsQuadraticFenchelCoupling (M i) c) (hc : 0 < c) (hD : 0 < D) (hG : 0 < G)
    (τ : ℕ) {T : ℕ} (hT : 0 < T)
    (y₀ : ∀ i, StrongDual ℝ (A i → ℝ)) (g : ∀ i, ℕ → StrongDual ℝ (A i → ℝ))
    (x : ℕ → ∀ i, A i → ℝ)
    (hx : ∀ t i, x t i = constDelayedFTRL (M i) (y₀ i) (g i) τ
      (Real.sqrt (2 * c * D / (G ^ 2 * (((τ : ℝ) + 1) * T)))) t)
    (hgrad : ∀ t < T, ∀ i (b : A i),
      expectedLoss ℓ i (x t) - lossVector ℓ i (x t) b ≤ g i t (x t i - Pi.single b 1))
    (hg : ∀ i, ∀ t < T, ‖g i t‖ ≤ G)
    (hbound : ∀ i (b : A i), (M i).fenchelCoupling (Pi.single b 1) (y₀ i) ≤ D) :
    IsApproxCoarseCorrelatedEquilibrium ℓ
      (G * Real.sqrt (2 * D * ((τ : ℝ) + 1) / (c * T)))
      (averageDistribution (fun t ↦ productDistribution (x t)) T) := by
  let η := Real.sqrt (2 * c * D / (G ^ 2 * (((τ : ℝ) + 1) * T)))
  have hx_mem : ∀ t i, x t i ∈ simplex (A i) := fun t i ↦ by
    rw [hx t i]
    exact delayedFTRL_mem _ _ _ _ _ _
  have hprod : ∀ t, productDistribution (x t) ∈ simplex (∀ j, A j) :=
    fun t ↦ productDistribution_mem (hx_mem t)
  rw [isApproxCoarseCorrelatedEquilibrium_averageDistribution_iff hprod hT]
  intro i b
  have hcongr : ∑ t ∈ range T, ∑ a, productDistribution (x t) a *
        (ℓ i a - ℓ i (deviate a i b)) =
      ∑ t ∈ range T, (expectedLoss ℓ i (x t) - lossVector ℓ i (x t) b) := by
    refine sum_congr rfl fun t _ ↦ ?_
    simp only [mul_sub, sum_sub_distrib, sum_productDistribution_mul]
    have hdev := sum_productDistribution_mul_deviate (ℓ := ℓ) (x t) i (fun _ ↦ b)
    rw [hdev, ← sum_mul, sum_eq_one_of_mem_simplex (hx_mem t i), one_mul]
  rw [hcongr]
  have hb_mem : (Pi.single b (1 : ℝ)) ∈ simplex (A i) := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · by_cases hjb : j = b <;> simp [hjb]
    · simp
  have hreg_i := constDelayedFTRL_sqrt_regret_le (hM i) hc hD hG (y₀ i)
    (fun t v ↦ g i t v) (g i) τ hT hb_mem
    (fun t _ ↦ by simp [map_sub]) (hg i) (hbound i b)
  have hsub_le : ∑ t ∈ range T, (expectedLoss ℓ i (x t) - lossVector ℓ i (x t) b) ≤
      ∑ t ∈ range T, (g i t (constDelayedFTRL (M i) (y₀ i) (g i) τ η t) -
        g i t (Pi.single b 1)) := by
    refine sum_le_sum fun t ht ↦ ?_
    have hg1 := hgrad t (mem_range.mp ht) i b
    rw [hx t i, map_sub] at hg1
    exact hg1
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hrate : G * Real.sqrt (2 * D * ((τ : ℝ) + 1) * T / c) =
      (G * Real.sqrt (2 * D * ((τ : ℝ) + 1) / (c * T))) * T := by
    have h1 : Real.sqrt (2 * D * ((τ : ℝ) + 1) * T / c) =
        Real.sqrt (2 * D * ((τ : ℝ) + 1) / (c * T)) * T := by
      calc Real.sqrt (2 * D * ((τ : ℝ) + 1) * T / c)
          = Real.sqrt ((2 * D * ((τ : ℝ) + 1) / (c * T)) * T ^ 2) := by
              congr 1; field_simp [hc.ne', hTpos.ne']
        _ = Real.sqrt (2 * D * ((τ : ℝ) + 1) / (c * T)) * Real.sqrt (T ^ 2) :=
              Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (2 * D * ((τ : ℝ) + 1) / (c * T)) * T := by rw [Real.sqrt_sq hTpos.le]
    rw [h1]
    ring
  exact (hsub_le.trans hreg_i).trans_eq hrate

end DelayedConvergence

end OptimizationDynamics.Game
