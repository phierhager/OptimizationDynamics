# Section 11 Checked Formalizations: Bandit & Discounted Regret Matching (`11.05`, `11.06`, `11.08`)

This guide documents the new modules upgrading Section 11 roadmap entries **`11.05`**
(Regret matching), **`11.06`** (Regret matching+), and **`11.08`** (Internal regret minimization)
from `Partial` to `Checked` on branch `work/p0-sec11-rm-internal-checked` (base `15d19c3`).

## New Modules

1. **`OptimizationDynamics/Convergence/Game/RegretMatchingPlusExtensions.lean`** (`11.06`,
   4 `@[main_result]` + supporting weighted/constant/polynomial theorems)
   - `linearWeightedRMPlus_avg_regret_le` (`[brown2019]`): exact `w_t = t + 1` linear-averaging
     Regret Matching+ average external regret bound `D √(2 |α| (2T + 1) / (3 T (T + 1))) ≤
     D √(4 |α| / (3 T))`.
   - `linearWeightedRMPlus_zerosum_approx_nash` (`[brown2019]`): two-player zero-sum matrix-game
     approximate Nash equilibrium bound at the exact linearly-averaged strategy profile `(x̄_T, ȳ_T)`.
   - `discountedRMPlus_regret_le` (`[brown2019]`): general telescoping discounted quadratic-potential
     bound for `DRM+` under arbitrary nonnegative discount schedules `δ : ℕ → ℝ` (plus
     horizon-uniform `discountedRMPlus_const_discount_le` and polynomial-averaging
     `drmPlus_polynomial_avg_regret_le`).
   - `dcfr_discounted_regret_le` (`[brown2019]`, Theorem 1): full two-sided `DCFR` discounted
     regret bound for arbitrary positive/negative discount schedules `0 ≤ dm t ≤ dp t` (covering
     canonical `DCFR(α_d, β_d, γ_d)` with `α_d ≥ β_d`, e.g. `α_d = 3/2, β_d = 0`).

2. **`OptimizationDynamics/Convergence/Game/BanditRegretMatching.lean`** (`11.05`, `11.08`,
   3 `@[main_result]` + `banditRegretMatching_sublinear_expected_regret_le`)
   - `uniformIco` / `uniformSeqMeasure := Measure.infinitePi (fun _ : ℕ ↦ uniformIco)` with exact
     inverse-CDF categorical sampler `sampleSimplex` and one-step Fubini lemma
     `integral_uniformSeqMeasure_step`.
   - `banditEstimator_unbiased_and_variance` (`[cesabianchi2006]`): exact conditional unbiasedness
     and conditional variance bound `B² |α| / γ` for `importanceWeightedLoss`.
   - `banditRegretMatching_expected_regret_le` (`[cesabianchi2006]`): Bochner expected external
     regret `B |α| √(2 T / γ) + γ B T` on the actual played bandit actions, plus tuned
     `banditRegretMatching_sublinear_expected_regret_le` achieving `(√2 + 1) B |α|^{2/3} T^{2/3}`.
   - `banditHartMasColell_expected_internal_and_swap_regret_le` (`[hart2000]`, `[cesabianchi2006]`):
     Bochner expected pairwise internal regret `B |α| √(2 T / γ)` and induced expected swap regret
     `B |α| √(2 |α| T / γ) + 2 γ B T` on the actual played actions using the importance-weighted
     Hart–Mas-Colell calibrated procedure (reinforcement / modified regret matching).

3. **`OptimizationDynamicsTest/OnlineLearning/RegretMatchingChecked.lean`**
   - Concrete Matching Pennies (`Fin 2`) instantiations across linear-averaging RM+, two-sided
     canonical `DCFR(3/2, 0)`, bandit importance-weighted regret matching, and bandit
     Hart–Mas-Colell internal/swap regret, plus `#print axioms` on all 7 `@[main_result]`
     declarations.

## Citations Added to `docs/references.bib`

- `brown2019` (`doi: 10.1609/aaai.v33i01.33011829`)
- `cesabianchi2006` (`doi: 10.1017/CBO9780511546921`)

All other cited entries (`hart2000`) reuse existing entries in `docs/references.bib`.
