# General-Sum Markov Perfect Equilibria (`17.13`, `17.14`, `17.15`, `17.21`)

This note summarizes the formalizations upgrading roadmap items **`17.13`**, **`17.14`**, **`17.15`**, and **`17.21`** in `OptimizationDynamics/Game/Stochastic/GeneralMPEExistence.lean`, building directly on `OptimizationDynamics/Game/Stochastic/GeneralMarkovGame.lean` with zero duplicate definitions.

## Main Results

- `coupled_bellman_system_iff_mpe` (`17.13`, `17.21`, `[maitra1996]`): bidirectional equivalence between full-history Markov perfection and the coupled Bellman evaluation + optimality fixed-point system on arbitrary measurable state spaces `S`, state-dependent compact metric Borel action spaces `A i`, and individual player discounts `discount i < 1`.
- `approximate_mpe_of_bellman_residual` (`17.14`, `[maitra1996]`): coupled one-step Bellman optimality residuals `ε i` guarantee global `ε i / (1 - discount i)` full-history behavioral `ε`-MPE optimality for every initial probability measure `μ₀`.
- `approximate_mpe_of_value_gap` (`17.14`, `[maitra1996]`): two-sided evaluation plus optimality residual certificate for approximate Markov perfection on arbitrary measurable state spaces.
- `stationary_value_lipschitz_in_profile` (`17.21`, `[shapley1953]`): explicit `(1 - discount i)⁻¹` perturbation bound on stationary evaluation fixed points.
- `stationary_mpe_unique_of_contraction` (`17.21`, `[shapley1953]`): uniqueness of coupled Bellman value tuples under joint sup-norm contraction.
- `fink_takahashi_mpe_exists` (`17.15`, `[fink1964]`): Fink–Takahashi stationary Markov perfect equilibrium existence for finite-player stochastic games on countable (including finite) discrete state spaces `S`, state-dependent compact metric continuous action spaces `A i`, individual discounts `discount i < 1`, Carathéodory continuous costs, and tight continuous transition kernels, proved via `fan_glicksberg_fixedPoint` on `(∀ i, S → WeakDual ℝ (A i →ᵇ ℝ)) × (∀ i, S → ℝ)`.
- `fink_finite_state_mpe_exists` (`17.15`, `[fink1964]`): finite-state corollary (tightness automatic).

## Boundary Note

General uncountable state spaces with merely measurable (discontinuous) transitions can lack stationary Markov perfect equilibria. `fink_takahashi_mpe_exists` holds on countable discrete state spaces with tight continuous transition kernels and arbitrary compact metric continuous action spaces; `coupled_bellman_system_iff_mpe`, `approximate_mpe_of_bellman_residual`, `approximate_mpe_of_value_gap`, `stationary_value_lipschitz_in_profile`, and `stationary_mpe_unique_of_contraction` require no topology or countability assumption on `S`.

## References

All citations reuse existing entries in `docs/references.bib`: `[fink1964]`, `[maitra1996]`, `[shapley1953]`.
