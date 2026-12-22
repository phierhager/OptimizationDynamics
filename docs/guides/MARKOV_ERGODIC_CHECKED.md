# General-State Ergodic Theorems, Mixing, and Non-Feller Drift (`4.09`, `4.10`, `4.12`)

This note summarizes the Lean 4 formalization upgrading roadmap entries **4.09**
(ergodic theorems for Markov chains), **4.10** (total variation mixing bounds), and
**4.12** (Foster–Lyapunov drift criteria) from finite or weakly continuous settings to
arbitrary measurable and standard-Borel state spaces.

## Modules

1. [`WeightedTV.lean`](../../OptimizationDynamics/Foundations/Probability/Kernel/WeightedTV.lean):
   Defines the Radon–Nikodym weighted total variation distance `weightedTV W μ ν` and
   the total variation distance `tvDist μ ν := weightedTV 1 μ ν` (equal to twice the
   classical supremum distance for probability measures, matching the finite `l1Distance`)
   on an arbitrary measurable space `S`. Establishes dominating-measure invariance,
   symmetry, triangle inequality, definiteness for positive weights, weight equivalence
   between `1 + β V` and `1 + V`, Hahn–Jordan splitting (`measureInf`, `measurePosPart`),
   attained integral duality (`exists_weightedTV_achieving`), Markov data processing
   (`tvDist_comp_le`), and completeness via a dominating series `ρ = ∑ 2^{-(n+1)} μ_n`
   and completeness of `L¹(ρ)` (`exists_limit_of_weightedTV_cauchy`).

2. [`NonFellerDrift.lean`](../../OptimizationDynamics/Probability/NonFellerDrift.lean) (**4.12**):
   Without topology, compactness, Feller continuity, standard-Borel assumptions, or
   aperiodicity, constructs the Nummelin taboo sub-Markov kernel `minorizedTaboo` from
   a minorization `∀ x ∈ C, α • ν ≤ K x` (`α > 0`) on a measurable set `C`. Under the
   geometric Foster–Lyapunov drift `∫⁻ V d(K x) ≤ λ V x + b 1_C(x)` (`λ < 1`, `V ≥ 1`),
   the renewal measure `∑_n T^n ∘ₘ ν` telescopes in mass, obeys an explicit finite
   `V`-moment bound `(∫⁻ V dν + b / α) / (1 - λ)`, and normalizes to an invariant
   probability measure (`foster_lyapunov_nonfeller_invariant_probability`). Extends to
   `m`-step small-set minorization (`foster_lyapunov_nonfeller_mstep_invariant_probability`)
   and global drift with sublevel minorization
   (`foster_lyapunov_sublevel_invariant_probability`), plus invariant moment and return-set
   lower bounds.

3. [`HarrisMixing.lean`](../../OptimizationDynamics/Convergence/MarkovChain/HarrisMixing.lean) (**4.10**):
   - **General-state Doeblin mixing** (`doeblin_tv_dist_contraction`,
     `doeblin_mstep_tv_dist_bound`, `doeblin_invariant_and_tv_convergence`):
     One-step and `m`-step minorization `∀ x, α • ν ≤ (K ^ m) x` yield unique invariant
     probability existence and every-horizon geometric TV mixing at rate
     `(1 - α) ^ (n / m)` on arbitrary measurable spaces.
   - **Hairer–Mattingly `V`-uniform geometric ergodicity**
     (`hairer_mattingly_seminorm_contraction`, `hairer_mattingly_weighted_tv_contraction`,
     `harris_geometric_ergodicity`, `harris_mstep_geometric_ergodicity`,
     `foster_lyapunov_geometric_ergodicity`):
     Under `∫⁻ V d(K x) ≤ γ V x + K_d` (`γ < 1`) and `m`-step sublevel minorization
     `∀ x, V x ≤ R → α • ν ≤ (K ^ m) x` (`0 < α ≤ 1`, `2 K_d < (1 - γ) R`), explicit
     constants `β = α / (2 (K_d + 1))` and `ᾱ ∈ (0, 1)` give strict weighted-TV
     contraction, unique finite-moment invariant probability existence via completeness,
     and every-horizon `V`-uniform geometric convergence in `weightedTV (1 + V)`, `tvDist`,
     and for all measurable observables `|f x| ≤ M (1 + V x)`.

4. [`HarrisErgodic.lean`](../../OptimizationDynamics/Convergence/MarkovChain/HarrisErgodic.lean) (**4.09**):
   - **Unbounded `V`-weighted Poisson equation** (`harris_unbounded_poisson_solution`,
     `harris_unbounded_poisson_unique`):
     Constructs the Green potential `g x = ∑' n, (P^n f x - ∫ f dπ)` for unbounded
     measurable observables `|f x| ≤ M (1 + V x)` with explicit `V`-norm bound
     `|g x| ≤ (C M / (1 - ρ)) (1 + V x)`, exact pointwise Poisson identity
     `g - P g = f - π(f)`, centering `∫ g dπ = 0`, and uniqueness up to additive constants.
   - **Expected ergodic averages** (`harris_expected_ergodic_average_le`):
     Explicit `O((1 + V x) / N)` error bound for unbounded `V`-dominated observables.
   - **Unbounded almost-sure Harris ergodic theorem**
     (`markovTrajectoryMeasure_condExp_succ_of_integrable`,
     `markovChain_unbounded_poisson_strong_law`,
     `harris_sampled_unbounded_ergodic_strong_law`):
     Extends the conditional transition identity on actual Ionescu–Tulcea trajectories to
     arbitrary `L¹` observables, proves conditional Jensen via truncation and endpoint
     decay via Borel–Cantelli, and derives almost-sure convergence of empirical averages
     for unbounded observables `|f x| ≤ M (1 + V x)` under `V²`-drift and sublevel
     minorization.

## Tests

[`MarkovErgodicChecked.lean`](../../OptimizationDynamicsTest/Probability/MarkovErgodicChecked.lean)
verifies the theorems on:

1. A non-compact, **non-Feller**, **non-Doeblin** Markov kernel on `ℝ` with a jump
   discontinuity at `|x| = 10` (both non-Feller and non-Doeblin properties are proved),
   deriving almost-sure empirical-average convergence for the unbounded observable
   `f(x) = x` along actual trajectories.
2. A periodic 2-cycle on `Bool` where `C ⊊ {V ≤ R}`, exercising non-Feller invariant
   existence without aperiodicity.
3. A 2-step Doeblin kernel on `Fin 3` with a proved failure of 1-step minorization.
4. `#print axioms` checks confirming every headline theorem uses only standard axioms.
