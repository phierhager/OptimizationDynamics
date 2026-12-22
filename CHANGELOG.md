# Release notes

## Unreleased

- Add an interactive knowledge graph of the library and its pinned mathlib to the academic site.
  Declarations and their verified statement and proof dependencies are exported from the
  compiled Lean environment (`lake exe knowledgegraph`). Inferred documentation, literature and
  namespace relationships are kept separate. CI regenerates the graph whenever the library
  changes. See [docs/KNOWLEDGE_GRAPH.md](docs/KNOWLEDGE_GRAPH.md).
- Simplify the academic site. The header links only Mathematics, Results, Knowledge graph,
  Registry and Documentation. Sources, citation and people move to the footer, and the home page
  names the maintainer. Registry pages use the site layout and render their statements.
- Derive the version, Lean toolchain and package name from single sources.
  `scripts/project_metadata.py sync` updates the static copies (`CITATION.cff`, Lake package
  version, README badge), and CI rejects copies that drift.
- Retry transient GitHub and Zenodo failures (timeouts, HTTP 429 and 5xx) when verifying
  published records, and wait up to 60 s per response. A slow Zenodo no longer stops the
  publication workflow before the site is deployed. Missing records and mismatches still fail
  at once. The deploy job refuses to publish while GitHub Pages builds from a branch.
- Key the cached API reference only by what it is generated from. Editing tests, examples,
  the knowledge graph exporter or site text no longer regenerates every API page.
- Add finite and measurable controlled-process interfaces with a PMF/kernel bridge and
  state and full state-action trajectory measures using mathlib's Ionescu–Tulcea construction.
  Prove the prescribed initial marginal and conditional next-state law under full-history
  randomized policies. Relate finite mixtures and invariant vectors exactly to PMF and measure bind.
- Add discounted finite MDP Bellman contractions, constructed values, deterministic stationary
  optimal policies, value and exact policy iteration, performance differences, and an attained
  occupancy linear-program optimum. Construct full state-action history laws and prove
  optimality against every randomized full-history policy. Reconstruct stationary policies
  from all feasible discounted occupancies and attain both primal and dual LP optima.
- Prove exact finite discounted policy iteration reaches the optimal value after finitely
  many improvements, including from a randomized initial policy.
- Construct the optimal action-value function by the Q-Bellman contraction. Prove exact
  Q-value iteration convergence and residual bounds, and a policy-loss guarantee for policies
  greedy with respect to approximate Q-functions.
- Prove the finite discounted policy-gradient theorem from a constructed invertible Bellman
  resolvent, including smooth parameterized return derivatives, the occupancy-weighted
  Q-gradient formula, and state-dependent baseline invariance.
- Identify the greedy policy-gradient gap with the occupancy-weighted Bellman residual.
  Prove gradient-gap domination and global optimality of first-order stationary tabular
  policies under an explicit positive state-occupancy coverage bound.
- Derive individual finite Markov-game policy gradients through exact best-response state
  occupancies, and characterize stationary Markov perfection by covered first-order policy
  stationarity for all players.
- Construct invariant probabilities for arbitrary nonempty finite chains. Prove Doeblin
  total-variation mixing, construct unique centered Poisson solutions, and bound expected
  empirical-average bias through the Poisson equation.
- Add general-sum Markov-game best-response MDPs and coupled Bellman characterizations,
  mixed Shapley iteration, and stationary randomized zero-sum saddle strategies.
- Extend the zero-sum saddle guarantees to all full-history behavioral opponents, using
  constructed state-action history laws and discounted Bellman verification.
- Certify approximate stationary saddle strategies from any Shapley continuation vector.
  Bound their full-history saddle gap by the Bellman residual and prove geometric strategy-gap
  bounds and actual-payoff convergence along Shapley iteration.
- Add discrete finite-horizon optimal feedback and finite discounted mean-field population
  uniqueness under strict Lasry–Lions monotonicity. The mean-field result is a finite occupancy
  specialization and does not assert consistency existence or PDE theory.
- Extend the taxonomy with `discountedMDP`, `discountedStochasticGame`, `valueIteration`,
  `policyEvaluation`, `policyIteration`, `finiteMarkovChain`, `markovTransition`, and
  `totalVariation`; preserve every existing vocabulary key.
- Add an itemized P0/P1/P2 coverage ledger and an external toolchain audit. See the
  [decision-process guide](docs/guides/DECISION_PROCESSES.md) for precise import and statement scope.

## v0.2.0 — 2026-12-15

- Add canonical Lp Minty pairings, including both endpoint exponents, and a bridge
  to the existing Minty variational-inequality convention.
- Add differentiable Bregman calculus and descent under the dual evolution identity,
  with a constructor connecting differentiable convex potentials to `BregmanRegularizerOn`.
- Add the L∞ dual-representation obstruction and the coefficient-level local weighted
  Minty counterexample, including its positive pairing in every Lp geometry.
- These additions are opt-in; the v0.1 default import and its API remain available.
  See [the Minty and Bregman guide](docs/guides/MINTY_BREGMAN.md).

## v0.1.0 — 2026-12-14

- The library and its accompanying documentation are licensed under Apache-2.0.
- The v0.1 result API uses snake case for canonical outcome phrases. Former spellings resolve
  through Lean aliases. The [literature index](docs/LITERATURE_NAMES.md) records the canonical
  names, search aliases, and deprecated spellings.
- Nesterov's direct accelerated proximal-gradient result uses the `acceleratedProximalGradient`
  taxonomy key. Ordinary proximal gradient and FISTA retain their respective keys.
- The convergence matrix specifies the squared residual in the extragradient best-iterate rates
  and the step-size condition for the variable-step Mirror-Prox Stampacchia gap rate.
- The discrete Minty convergence module is available as `Convergence.Minty.Discrete`. The
  former variational-stability import remains a compatibility module.
- The citation gate checks the index and naming grammar for every headline and classified result.
- The exponential-weight multiplicative-weights aliases identify Hedge. The positive-simplex
  entropy mirror step has an exact normalized exponentiated-gradient identity. The ULA and
  resolvent-iteration names point to the existing Langevin and proximal point recursions.

- `kkt_iff_lagrangianVI` puts KKT first, and its legacy counterpart retains the VI-first statement.
- Chambolle–Pock and PDHG, Popov and past extragradient, and optimistic gradient and OGDA share
  aliases where the updates agree. Generic optimistic mirror descent has its own taxonomy key.
- Interpolation lives in `Complexity.Interpolation`, with compatibility imports under `Operator`.
  The new `Complexity`, `Control`, and `DistributedOptimization` entry points cover performance
  certificates and lower bounds, quadratic feedback certificates, and consensus, respectively.

- Canonical proximal, VI, and splitting names now live under `Prox`, `VI`, and `Splitting`.
  The old root names still resolve, with deprecation messages for renamed steps and rates.
  Use `Splitting.forwardBackwardStep` and `Splitting.forwardBackwardIterate` for the step and
  trajectory.
- Import `OptimizationDynamics.VI.NormalConeCharacterization` in place of `VI.NormalCone`.
  The split KKT developments are available through `VI.KKT.Basic`, `VI.KKT.Saddle`, and
  `VI.KKT.Existence`, with `VI.KKT` providing the entire development.
- Eight opt-in topic imports provide curated entry points. The
  [formalization guide](docs/FORMALIZATION.md) links them to examples and theorem chains.
  Import checks cover these entry points and the analysis boundary.

- The default import provides VI foundations, proximal geometry, sequence and stochastic tools,
  and the mirror descent and Mirror-Prox iterations. Use `OptimizationDynamics.Convergence.MirrorProx.Ergodic`
  for its ergodic bounds, and `OptimizationDynamics.Game.Equilibrium` or
  `OptimizationDynamics.Game.CorrelatedEquilibrium` for the equilibrium APIs.
- Monotone operators, variational inequalities and their natural residual, Bregman geometry,
  metric projection, and proximal oracles.
- Set-valued monotone operators, Minty surjectivity, convex subdifferentials, and the Moreau
  envelope gradient. Weak convergence of proximal point, Krasnosel'skiĭ–Mann, and splitting
  methods, and strong convergence of Halpern iteration.
- Proximal-gradient and FISTA objective bounds, the Chambolle–Pock ergodic saddle-gap bound,
  projected-gradient contraction for strongly monotone VIs, and gradient-flow estimates.
- Direct strongly convex proximal acceleration, classical subgradient rates, and the sharp
  optimal-fixed-step gradient-descent distance certificate with a quadratic equality case.
- LaSalle invariance and relative stability, asymptotic pseudotrajectories and internally
  chain transitive limit sets for bounded perturbed Marchaud inclusions, and convergence of
  the discrete zero-sum fictitious-play saddle gap.
- Bregman Lagrangian energy and objective bounds, and a Nesterov mesh estimate at a regular
  solution of the accelerated ODE.
- Robbins–Monro almost-sure convergence, the Hedge regret bound, and finite potential-game
  dynamics. Bilinear gradient descent–ascent and extragradient have explicit distance laws.
- Mirror descent objective rates for bounded subgradients and relative smoothness. Deterministic
  Mirror-Prox ergodic, best-iterate, and last-iterate results, including a geometric bound under a
  strong Minty condition. Two-step Euclidean extragradient covers weak Minty operators.
- Expected ergodic bounds for stochastic Mirror-Prox and pathwise almost-sure convergence results
  for stochastic mirror descent at a strict Minty solution.
- Nash, correlated, and coarse correlated equilibria, minimax for zero-sum matrix games, and
  Bayesian games with common priors and stability under perturbations.
- Conditional expectations for fresh sampling, Hoeffding concentration, pathwise recursions,
  and the threshold prophet inequality.
- Quantile couplings and the Wasserstein-1 identity on the real line, and the Hopf–Lax semigroup
  and its spatial Lipschitz estimate.
- A citation index, a convergence matrix, and a Lean API reference for the selected corpus.
- Lean and mathlib v4.34.1.
