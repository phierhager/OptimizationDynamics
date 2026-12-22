# Section 27 Taxonomies, Dependency Graphs, and Reusable Certificates (`27.11`, `27.12`, `27.14`, `27.19`, `27.23`)

This note summarizes the formalization and tooling closing Section 27 entries **`27.11`**,
**`27.12`**, **`27.14`**, **`27.19`**, and **`27.23`** under
`OptimizationDynamics.Unification`:

1. **`27.11` — Weak, strong, and distributional convergence modes**
   ([`ConvergenceModeTaxonomy.lean`](../../OptimizationDynamics/Unification/ConvergenceModeTaxonomy.lean)):
   - `strong_implies_weak_convergence_hilbert` (`[brezis2011]`): norm convergence implies weak
     convergence on arbitrary real inner product spaces.
   - `strong_iff_weak_and_norm_hilbert` (`[brezis2011]`): Radon–Riesz / Kadec–Klee equivalence.
   - `weak_not_implies_strong_hilbert_separation` (`[brezis2011]`): explicit orthonormal basis
     separation witness on `lp (fun _ : ℕ ↦ ℝ) 2`.
   - `lp_implies_in_measure_convergence` (`[kallenberg2021]`): `L^p` (`p ≥ 1`) implies
     `TendstoInMeasure` via Markov's inequality on arbitrary measure spaces.
   - `as_implies_in_measure_and_bounded_lipschitz_law` (`[kallenberg2021]`): full chain
     `a.s. → in measure → bounded-Lipschitz convergence in distribution` on finite measure spaces.
   - `in_distribution_not_in_measure_separation` (`[kallenberg2021]`): symmetric Bernoulli(1/2)
     witness converging in law while failing to converge in measure, a.s., or `L¹`.

2. **`27.12` — Equilibrium existence taxonomy**
   ([`EquilibriumExistenceTaxonomy.lean`](../../OptimizationDynamics/Unification/EquilibriumExistenceTaxonomy.lean)):
   - `EquilibriumClass` and `ExistenceAssumptionProfile` enumerating the library's equilibrium
     existence landscape.
   - `finite_equilibrium_existence_chain` (`[nash1951]`): composes mixed Nash → product CE → CCE
     and positive-temperature logit QRE existence.
   - `ce_strictly_larger_than_product_nash` (`[aumann1974]`): 2×2 coordination game witnessing a
     correlated equilibrium strictly outside the product mixed-Nash distributions.
   - `tvs_convex_nash_subsumes_finite_mixed` (`[nash1951]`): recovers finite mixed-Nash existence
     directly from `exists_isNashEquilibrium_of_convexOn` on compact simplexes.
   - `markov_perfect_subsumes_stage_nash` (`[fink1964]`): single-state `FiniteMarkovGame`
     equilibrium projects directly to a stage-game mixed Nash equilibrium.

3. **`27.14` — Sample, oracle, and communication complexity taxonomy**
   ([`ComplexityTaxonomy.lean`](../../OptimizationDynamics/Unification/ComplexityTaxonomy.lean)):
   - `ComplexityModel` and `ComplexityProfile` exponent representation.
   - `regret_to_sample_complexity_conversion` (`[lattimore2020]`): general `α ∈ (0, 1)` conversion
     with exact `α = 1/2 ↦ C² / ε²` and `α = 2/3 ↦ C³ / ε³` specializations.
   - `pac_median_majority_amplification` (`[lattimore2020]`): exact discrete binomial Chernoff
     bound `≤ exp(-2 k (p - 1/2)²)` yielding `O(log(1/δ) / (p - 1/2)²)` confidence amplification.
   - `first_order_oracle_vs_sample_rate_separation` (`[nemirovski1983]`): exact crossover ratios
     across `(ε^{-1/2}, ε^{-1}, ε^{-2})`.
   - `communication_rounds_consensus_taxonomy` (`[boyd2011]`): exact `K ≥ log(D₀ / ε) / γ`
     consensus round complexity, linear edge-message cost, and spectral-gap topology separation.

4. **`27.19` — Theorem dependency graphs**
   ([`TheoremDependencyGraph.lean`](../../OptimizationDynamics/Unification/TheoremDependencyGraph.lean),
   [`scripts/theorem_dep_graph.py`](../../scripts/theorem_dep_graph.py),
   [`THEOREM_DEPENDENCY_GRAPH.md`](../THEOREM_DEPENDENCY_GRAPH.md)):
   - Formal DAG acyclicity (`dep_dag_acyclic_of_topo_rank`), well-founded soundness induction
     (`dep_dag_well_founded_induction`), and transitive axiom-closure soundness
     (`dep_dag_axiom_closure_sound`).
   - Executable Python dependency analyzer checking acyclicity across the entire repository,
     computing topological layers/depth/hubs, and emitting Mermaid & JSON exports, with unit
     tests in [`scripts/tests/test_theorem_dep_graph.py`](../../scripts/tests/test_theorem_dep_graph.py).

5. **`27.23` — Reusable exact-rational numerical certificate interfaces**
   ([`ReusableCertificates.lean`](../../OptimizationDynamics/Unification/ReusableCertificates.lean)):
   - `RatPSDMatrixCert` with decidable `Bool` checker `verify`, Hilbert-space soundness
     (`rat_psd_cert_sound_hilbert`, `[taylor2017]`), and conic closure
     (`rat_psd_cert_compose_conic`, `[boyd2004]`).
   - `RatDiscreteLyapunovCert` and exact rational discrete/continuous Lyapunov decay theorems
     (`rat_lyapunov_cert_discrete_decay`, `rat_lyapunov_cert_continuous_decay`, `[boyd2004]`).
   - `RatDualityGapCert` and exact rational primal-dual gap soundness
     (`rat_duality_gap_cert_sound`, `[boyd2004]`).
