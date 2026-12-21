# Deterministic Control and Controlled Transition Kernels (`26.08`)

This note summarizes the cross-field bridge formalizing roadmap item **`26.08`** in `OptimizationDynamics/OptimalControl/DeterministicKernelBridge.lean`, connecting deterministic discrete-time dynamics, finite controlled processes, and continuous-time Carathéodory–Lipschitz ODE / control systems directly to Mathlib Markov transition kernels, Ionescu–Tulcea trajectory laws, and discounted occupation measures.

## Main Results

- `deterministic_kernel_integral_eq`: exact Bochner integral identity for `deterministicControlledProcess` and randomized policy transitions on arbitrary measurable spaces `S, U` (for any strongly measurable `φ : S → ℝ`).
- `deterministic_policy_transition_eq_dirac`: closed-loop deterministic feedback transitions equal `Kernel.deterministic (fun s ↦ f s (π s))`, and their `n`-fold Markov pushforwards equal pushforwards along deterministic orbit iterates.
- `deterministic_trajectory_law_eq_dirac`: exact Ionescu–Tulcea `stateMarginal`, `jointMarginal`, and `unnormalizedOccupationMeasure` identities for deterministic policies on arbitrary measurable spaces (`[puterman1994]`).
- `deterministic_discounted_return_eq_tsum`: exact equality between Ionescu–Tulcea expected discounted return and the deterministic infinite-horizon discounted cost series (`[puterman1994]`).
- `caratheodory_flow_kernel_chapman_kolmogorov`: two-parameter deterministic Markov transition kernels induced by `ODE.IsLocallyCaratheodoryLipschitz` flows on arbitrary complete real Banach spaces satisfy `P_{s, s} = Kernel.id`, exact Chapman–Kolmogorov composition `P_{r, t} ∘ₖ P_{s, r} = P_{s, t}`, and exact Koopman expectation evolution (`[kallenberg2021]`).
- `controlled_caratheodory_kernel_concat`: continuity-induced Borel Markov transition kernels for `ControlledCaratheodorySystem` trajectories on arbitrary complete real Banach spaces, equating terminal Mayer costs to kernel expectations and switching concatenations to exact Chapman–Kolmogorov kernel compositions (`[bardi1997]`).
- `finite_deterministic_process_kernel_eq`: exact agreement between `FiniteControlledProcess.toControlledMarkovProcess` (on point-mass simplex rows) and `deterministicControlledProcess` on finite discrete spaces.

## References

All citations reuse existing entries in `docs/references.bib`:
- `[bardi1997]` — Bardi and Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of Hamilton–Jacobi–Bellman Equations*.
- `[kallenberg2021]` — Kallenberg, *Foundations of Modern Probability* (3rd ed.).
- `[puterman1994]` — Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*.
