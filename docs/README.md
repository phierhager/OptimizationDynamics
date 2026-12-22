# Documentation index

Core handbooks and indexes live at `docs/`; all `254` topic and section guides live
in `docs/guides/` (with consistent `SECTION*_` naming). For the full Lean module list and
theorem chains, see [FORMALIZATION.md](FORMALIZATION.md).

## Core indexes and tooling

- [RESEARCH_PROGRAM.md](RESEARCH_PROGRAM.md) — P0/P1/P2 research program and coverage ledger
- [FORMALIZATION.md](FORMALIZATION.md) — Optimization dynamics formalization coverage
- [RESULTS_MATRIX.md](RESULTS_MATRIX.md) — Results matrix
- [LITERATURE_NAMES.md](LITERATURE_NAMES.md) — Literature names
- [CITATIONS.md](CITATIONS.md) — Citation index
- [RESULT_REGISTRY.md](RESULT_REGISTRY.md) — Independent mathematical result registry
- [KNOWLEDGE_GRAPH.md](KNOWLEDGE_GRAPH.md) — Interactive knowledge graph
- [RELEASE.md](RELEASE.md) — Preparing a release
- [THEOREM_DEPENDENCY_GRAPH.md](THEOREM_DEPENDENCY_GRAPH.md) — Theorem and Module Dependency Graph (27.19)
- [FORMATHLIB_UPSTREAM_STAGING.md](FORMATHLIB_UPSTREAM_STAGING.md) — ForMathlib Upstream Staging Audit (27.04)
- [UPSTREAM_AND_DEDUP_AUDIT.md](UPSTREAM_AND_DEDUP_AUDIT.md) — Upstream Compatibility, Dependency, and Deduplication Audit (27.01–27.03)
- [UPSTREAM_COMPATIBILITY.md](UPSTREAM_COMPATIBILITY.md) — Upstream compatibility audit
- [FORMALIZATION_BLUEPRINTS.md](FORMALIZATION_BLUEPRINTS.md) — Formalization Blueprints for Major Developments (27.20)

## Analysis, variational geometry, and convex duality (14)

- [AUMANN_INTEGRALS.md](guides/AUMANN_INTEGRALS.md) — Integrable selections and the raw Aumann integral
- [CLARKE.md](guides/CLARKE.md) — Clarke generalized gradients
- [CRITICAL_SECOND_ORDER_SUBGRAD_CHECKED.md](guides/CRITICAL_SECOND_ORDER_SUBGRAD_CHECKED.md) — General Criticality, Nonsmooth Second-Order Optimality, and Subgradient Methods (6.01, 6.02, 6.13)
- [FENCHEL_DUALITY.md](guides/FENCHEL_DUALITY.md) — Fenchel dual attainment and subdifferential calculus
- [FIXED_POINTS.md](guides/FIXED_POINTS.md) — Fixed-point and equilibrium-existence interfaces
- [GENERAL_MEASURE_VARIATIONAL_INEQUALITIES.md](guides/GENERAL_MEASURE_VARIATIONAL_INEQUALITIES.md) — General native probability variational inequalities
- [MEASURABLE_SELECTION.md](guides/MEASURABLE_SELECTION.md) — Measurable selection and compact measurable optimization
- [MEASURE_VARIATIONAL_INEQUALITIES.md](guides/MEASURE_VARIATIONAL_INEQUALITIES.md) — Native compact probability variational inequalities
- [MINIMAX.md](guides/MINIMAX.md) — Minimax and variational-inequality existence
- [PARAMETRIC_OPTIMIZATION.md](guides/PARAMETRIC_OPTIMIZATION.md) — Parametric optimization and Berge's theorem
- [REGULARITY_MOSCO_SENSITIVITY_CHECKED.md](guides/REGULARITY_MOSCO_SENSITIVITY_CHECKED.md) — Metric Regularity, Mosco/Epi-Convergence, and Parametric Sensitivity (2.15, 2.17, 2.18)
- [ROCKAFELLAR.md](guides/ROCKAFELLAR.md) — Cyclic monotonicity and convex potential construction
- [VARIATIONAL_FOUNDATIONS_CHECKED.md](guides/VARIATIONAL_FOUNDATIONS_CHECKED.md) — Variational Foundations (2.01, 2.02, 2.08, 2.16, 2.20)
- [VARIATIONAL_GEOMETRY.md](guides/VARIATIONAL_GEOMETRY.md) — Subgradients and variational tangent and normal geometry

## Monotone operators, VIs, and optimization algorithms (41)

- [ALM_ADMM_CHECKED.md](guides/ALM_ADMM_CHECKED.md) — Conic Augmented Lagrangian, Rockafellar Method of Multipliers, and Two-Block ADMM (5.12–5.14)
- [ANCHORED_ADAPTIVE_LOWER_CHECKED.md](guides/ANCHORED_ADAPTIVE_LOWER_CHECKED.md) — Anchored, Adaptive, and Lower-Bound VI Results (7.21, 7.22, 7.23)
- [BLOCK_COORDINATE.md](guides/BLOCK_COORDINATE.md) — Constructed exact block-coordinate minimization
- [BREGMAN_HYPO_CHECKED.md](guides/BREGMAN_HYPO_CHECKED.md) — Section 7.15–7.17: Bregman Resolvents, Variable-Metric Splitting, and Hypomonotone Operators
- [COMB_BCO_LOWER_BOUND_CHECKED.md](guides/COMB_BCO_LOWER_BOUND_CHECKED.md) — Section 12 Formalization: Combinatorial Bandits, BCO, and Bandit Lower Bounds (12.16–12.18)
- [COMM_DECENTRALIZED_EQ_LOWER_CHECKED.md](guides/COMM_DECENTRALIZED_EQ_LOWER_CHECKED.md) — Communication, Decentralized, and Equilibrium Complexity Lower Bounds (9.16–9.18)
- [COMPLEMENTARITY_CHECKED.md](guides/COMPLEMENTARITY_CHECKED.md) — Mixed, linear, and nonlinear complementarity theory (7.09–7.11)
- [CONIC_AND_ADMM.md](guides/CONIC_AND_ADMM.md) — Linear Programming, Conic Duality, Method of Multipliers, and ADMM
- [CONIC_CHECKED.md](guides/CONIC_CHECKED.md) — Section 5 Conic, Simplex, Hilbert-Cone, and Barrier Formalization (5.01–5.04, 5.06)
- [CONNECTIVITY_ASYNC_CHECKED.md](guides/CONNECTIVITY_ASYNC_CHECKED.md) — Unbounded Joint Connectivity and Asynchronous Consensus (21.04, 21.07)
- [DCA_MM_PALM_CHECKED.md](guides/DCA_MM_PALM_CHECKED.md) — PALM/iPALM, General DCA, and Inexact/Stochastic MM/MISO (6.08–6.10)
- [DISTRIBUTED_CHECKED.md](guides/DISTRIBUTED_CHECKED.md) — Section 21 Checked Formalizations: DGD, Gradient Tracking, and EXTRA (21.08–21.10)
- [DISTRIBUTED_OPTIMIZATION.md](guides/DISTRIBUTED_OPTIMIZATION.md) — Distributed and Decentralized Optimization (21.01–21.11)
- [FINITE_POPULATION_APPROXIMATION.md](guides/FINITE_POPULATION_APPROXIMATION.md) — Native finite-population mean-field approximation
- [FW_BCD_CHECKED.md](guides/FW_BCD_CHECKED.md) — Frank–Wolfe and Block-Coordinate Descent Deepening (5.08, 5.10, 5.11)
- [FW_PR_BOUNDEDNESS_CHECKED.md](guides/FW_PR_BOUNDEDNESS_CHECKED.md) — Pairwise/Fully Corrective Frank–Wolfe, Stochastic Boundedness, and Nonlinear Polyak–Ruppert
- [GENERAL_ORDINAL_VI_OCC_ENTROPY_CHECKED.md](guides/GENERAL_ORDINAL_VI_OCC_ENTROPY_CHECKED.md) — Section 17.28–17.32: Ordinal MPG, Policy Monotonicity, VI, Occupancy, and Entropy
- [HEAVY_TAIL_ROBUST_CLIP_CHECKED.md](guides/HEAVY_TAIL_ROBUST_CLIP_CHECKED.md) — Heavy-Tail Clipped SGD, Robust Estimation, and (L₀, L₁)-Smoothness (8.10–8.12)
- [IPM_CP_CUTTING_PLANE_CHECKED.md](guides/IPM_CP_CUTTING_PLANE_CHECKED.md) — Section 5 Checked Formalizations: Central Paths, Interior-Point Methods, and Cutting Planes
- [MINTY_BREGMAN.md](guides/MINTY_BREGMAN.md) — Weighted Minty and Bregman calculus
- [MONOTONE_BREGMAN_ORACLE_CHECKED.md](guides/MONOTONE_BREGMAN_ORACLE_CHECKED.md) — Section 9.10–9.12: Monotone Interpolation, Bregman Interpolation, and Resisting Oracles
- [MONOTONE_SUMS.md](guides/MONOTONE_SUMS.md) — Maximal monotone sums
- [NONCONVEX_OPTIMIZATION.md](guides/NONCONVEX_OPTIMIZATION.md) — Nonconvex Optimization Theory: Second-Order Stationarity, DCA/MM, Weakly Convex, Second-Order, Quasi-Newton, Strict-Saddle Avoidance, Oracle Lower Bounds, and Bilevel Optimization
- [NONCONVEX_PROX.md](guides/NONCONVEX_PROX.md) — Nonconvex proximal points and backtracking
- [NONMONOTONE_EXTRAGRADIENT_CHECKED.md](guides/NONMONOTONE_EXTRAGRADIENT_CHECKED.md) — Nonmonotone Extragradient, Sharp Weak-Minty Rates, and Stochastic Optimistic Gradient (7.18–7.20)
- [ORACLE_LOWER_BOUNDS_CHECKED.md](guides/ORACLE_LOWER_BOUNDS_CHECKED.md) — Oracle Lower Bounds (9.13, 9.14, 9.15)
- [PEP_SDP_SHARP_GD_CHECKED.md](guides/PEP_SDP_SHARP_GD_CHECKED.md) — SDP Dual Certificates, Verified Rational Certificates, and Sharp Gradient Descent Rates (9.04–9.06)
- [PROXIMAL_ALTERNATING.md](guides/PROXIMAL_ALTERNATING.md) — Constructed proximal alternating minimization
- [PROXLINEAR_TR_CUBIC_CHECKED.md](guides/PROXLINEAR_TR_CUBIC_CHECKED.md) — Prox-Linear, Trust-Region, and Adaptive Cubic Regularization (6.14–6.16)
- [QVI_GVI_GNE_CHECKED.md](guides/QVI_GVI_GNE_CHECKED.md) — Quasi-Variational Inequalities, Generalized Variational Inequalities, and Generalized Nash–QVI Equivalence (7.04, 7.05, 7.12)
- [RANDOMIZED_COORDINATE.md](guides/RANDOMIZED_COORDINATE.md) — Actual randomized block-gradient paths
- [RIEMANNIAN_ADVANCED_CHECKED.md](guides/RIEMANNIAN_ADVANCED_CHECKED.md) — Advanced Riemannian Optimization & Information Geometry (22.12–22.18)
- [RIEMANNIAN_ALGORITHMS_CHECKED.md](guides/RIEMANNIAN_ALGORITHMS_CHECKED.md) — Riemannian Optimization Algorithms (22.06–22.11)
- [RIEMANNIAN_FOUNDATIONS_CHECKED.md](guides/RIEMANNIAN_FOUNDATIONS_CHECKED.md) — Riemannian Geometry Foundations (22.01–22.05)
- [ROBUST_ADAPTIVE_CHECKED.md](guides/ROBUST_ADAPTIVE_CHECKED.md) — Adaptive Proximal/Primal–Dual, Robust SDP/AARC, and General Wasserstein DRO (5.15, 5.19, 5.23, 5.24)
- [SGD_HIGH_PROB_CHECKED.md](guides/SGD_HIGH_PROB_CHECKED.md) — General SGD, Biased/Markovian SGD, and High-Probability Bounds (8.01, 8.02, 8.09)
- [SUBDIFF_KL.md](guides/SUBDIFF_KL.md) — Intrinsic subdifferential KL inequalities
- [VARIANCE_REDUCTION_CHECKED.md](guides/VARIANCE_REDUCTION_CHECKED.md) — Finite-Sum Variance Reduction: SVRG, SAGA, SARAH, SPIDER (8.17–8.20)
- [VI_GENERAL_CHECKED.md](guides/VI_GENERAL_CHECKED.md) — General Infinite-Dimensional Variational Inequalities (7.02, 7.03, 7.13, 7.14)
- [ZEROSUM_GENERAL_EXTRA_CHECKED.md](guides/ZEROSUM_GENERAL_EXTRA_CHECKED.md) — General Zero-Sum Stochastic Game Value Iteration, Minimax, and Exploitability (17.20, 17.22, 17.25)
- [ZEROTH_ORDER_COMPOSITIONAL_CHECKED.md](guides/ZEROTH_ORDER_COMPOSITIONAL_CHECKED.md) — Zeroth-Order (8.21) and Stochastic Compositional (8.22) Optimization

## Dynamical systems, flows, and inclusions (18)

- [CARATHEODORY.md](guides/CARATHEODORY.md) — Constructed Carathéodory solutions
- [DIFFERENTIAL_INCLUSIONS.md](guides/DIFFERENTIAL_INCLUSIONS.md) — Constructed differential-inclusion trajectories
- [DISPLACEMENT_GEODESICS.md](guides/DISPLACEMENT_GEODESICS.md) — Constructed W2 displacement geodesics and convex potential energies
- [DYNAMICS_FLOWS_CHECKED.md](guides/DYNAMICS_FLOWS_CHECKED.md) — Dynamical Systems, Maximal Local Flows, Lyapunov Stability, and ISS (3.01–3.05, 3.12–3.14)
- [FEEDBACK_COST_VIABILITY_CHECKED.md](guides/FEEDBACK_COST_VIABILITY_CHECKED.md) — Feedback Policies, Finite-Horizon Costs, and State-Constrained Viability (13.04, 13.07, 13.09)
- [FILIPPOV.md](guides/FILIPPOV.md) — Constructed Filippov solutions
- [FILIPPOV_RELAXED_VARIATIONS_CHECKED.md](guides/FILIPPOV_RELAXED_VARIATIONS_CHECKED.md) — Filippov–Cesari Existence, Relaxed Controls, and Solution-Operator Variations (13.12–13.14)
- [GRADIENT_FLOWS.md](guides/GRADIENT_FLOWS.md) — Constructed gradient flows and limiting targets
- [HYPERBOLIC_ATTRACTORS_CHECKED.md](guides/HYPERBOLIC_ATTRACTORS_CHECKED.md) — Hyperbolic Dynamics, Invariant Manifolds, and Global Attractors (3.17–3.19) — Checked
- [INCLUSIONS_MARCHAUD_FILIPPOV_CHECKED.md](guides/INCLUSIONS_MARCHAUD_FILIPPOV_CHECKED.md) — Differential inclusions, Marchaud maps, and Filippov solutions (3.06–3.08)
- [INVARIANCE_AND_INPUTS.md](guides/INVARIANCE_AND_INPUTS.md) — Forward invariance and input-to-state bounds
- [NAGUMO.md](guides/NAGUMO.md) — Nagumo tangency for constructed flows
- [ODE_FLOWS.md](guides/ODE_FLOWS.md) — Constructed global ODE evolution and flows
- [PROJECTED_FLOWS.md](guides/PROJECTED_FLOWS.md) — Constructed projected dynamics
- [RECURRENCE.md](guides/RECURRENCE.md) — Poincaré recurrence from invariant-measure data
- [SEMIGROUP_SPECTRAL_CHECKED.md](guides/SEMIGROUP_SPECTRAL_CHECKED.md) — Semigroup, Spectral Stability, Indirect Lyapunov, and Crandall–Liggett Formalization
- [SINGULAR_HYBRID_APPROX_CHECKED.md](guides/SINGULAR_HYBRID_APPROX_CHECKED.md) — Singular Perturbation, Two-Timescale, Hybrid, and Approximation Theorems (3.21–3.24)
- [VIABILITY_INVARIANCE_CHECKED.md](guides/VIABILITY_INVARIANCE_CHECKED.md) — Viability, Forward Invariance, and Nonmonotone Projected Dynamical Systems (3.09, 3.10, 3.11)

## Probability, martingales, and stochastic calculus (31)

- [COUPLING_CONCENTRATION_CHECKED.md](guides/COUPLING_CONCENTRATION_CHECKED.md) — Maximal Couplings, Nonproper/Harris Wasserstein Mixing, and Harris Concentration (4.11, 4.13, 4.18)
- [COUPLING_MIXING.md](guides/COUPLING_MIXING.md) — Couplings and Wasserstein mixing of actual Markov laws
- [DOOB_L2.md](guides/DOOB_L2.md) — Strong scalar Doob L² bounds
- [GAUSSIAN_GIBBS_SAMPLING.md](guides/GAUSSIAN_GIBBS_SAMPLING.md) — Native Gaussian Gibbs sampling with actual target-law error
- [GAUSSIAN_PARTICLE_CHAOS.md](guides/GAUSSIAN_PARTICLE_CHAOS.md) — Gaussian mean-feedback particles and quantitative chaos
- [GENERAL_MARKOV_CHECKED.md](guides/GENERAL_MARKOV_CHECKED.md) — General-state Markov chains: invariant distributions, irreducibility, periods, and Poisson equations
- [GLOBAL_WIENER_ATTRACTION.md](guides/GLOBAL_WIENER_ATTRACTION.md) — Almost-sure attraction on the original full time axis
- [GLOBAL_WIENER_SDE.md](guides/GLOBAL_WIENER_SDE.md) — One original Wiener SDE solution on the whole time axis
- [IRREDUCIBLE_MARKOV_CONFIDENCE.md](guides/IRREDUCIBLE_MARKOV_CONFIDENCE.md) — Confidence from original finite irreducibility
- [ITO_INTEGRAL.md](guides/ITO_INTEGRAL.md) — Constructed predictable square-integrable Brownian integration
- [LIPSCHITZ_SDE.md](guides/LIPSCHITZ_SDE.md) — Constructed scalar Lipschitz Wiener SDEs
- [MARKOV_CONCENTRATION.md](guides/MARKOV_CONCENTRATION.md) — Finite-sample concentration on actual Markov paths
- [MARKOV_ERGODIC_CHECKED.md](guides/MARKOV_ERGODIC_CHECKED.md) — General-State Ergodic Theorems, Mixing, and Non-Feller Drift (4.09, 4.10, 4.12)
- [MARKOV_STRONG_LAW.md](guides/MARKOV_STRONG_LAW.md) — Almost-sure empirical limits on actual Markov paths
- [MARTINGALE_BERNSTEIN.md](guides/MARTINGALE_BERNSTEIN.md) — Variance-sensitive martingale and Markov-sampling bounds
- [MARTINGALE_CENTRAL_LIMIT.md](guides/MARTINGALE_CENTRAL_LIMIT.md) — Gaussian limits from original martingale data
- [MARTINGALE_CONCENTRATION_CHECKED.md](guides/MARTINGALE_CONCENTRATION_CHECKED.md) — Checked martingale CLT, sharp Freedman/Bernstein, and Abbasi-Yadkori self-normalized concentration
- [MARTINGALE_FREEDMAN.md](guides/MARTINGALE_FREEDMAN.md) — Time-uniform Freedman bounds with actual predictable variance
- [MARTINGALE_SELF_NORMALIZED.md](guides/MARTINGALE_SELF_NORMALIZED.md) — Self-normalized confidence from the actual predictable variance
- [SAMPLING_AND_CHAOS_CHECKED.md](guides/SAMPLING_AND_CHAOS_CHECKED.md) — Nonasymptotic Sampling, Propagation of Chaos, and General Polish Mean-Field Games
- [SECTION16_SDE_EXISTENCE_CHECKED.md](guides/SECTION16_SDE_EXISTENCE_CHECKED.md) — Section 16.04–16.06 Controlled SDEs & Existence
- [STRONG_MARKOV.md](guides/STRONG_MARKOV.md) — Strong Markov property of constructed discrete chains
- [STRONG_MARKOV_SDI_CHECKED.md](guides/STRONG_MARKOV_SDI_CHECKED.md) — Strong Markov Property and Multidimensional Stochastic Differential Inclusions (4.06, 4.22)
- [WIENER_CALCULUS.md](guides/WIENER_CALCULUS.md) — Constructed continuous Wiener integration and Ito's formula
- [WIENER_EULER.md](guides/WIENER_EULER.md) — Original Wiener Euler states and predictable steps
- [WIENER_EULER_CONVERGENCE.md](guides/WIENER_EULER_CONVERGENCE.md) — Original Euler–Maruyama mean-square convergence
- [WIENER_EULER_UNIFORM.md](guides/WIENER_EULER_UNIFORM.md) — Original continuous Euler–Maruyama strong convergence
- [WIENER_FORWARD_EQUATION.md](guides/WIENER_FORWARD_EQUATION.md) — Original Wiener expectations and weak diffusion laws
- [WIENER_INFINITE_INTEGRAL.md](guides/WIENER_INFINITE_INTEGRAL.md) — Original Wiener integration on the whole half-line
- [WIENER_LINEAR_MOMENTS.md](guides/WIENER_LINEAR_MOMENTS.md) — Exact original linear Wiener moments
- [WIENER_MOMENTS.md](guides/WIENER_MOMENTS.md) — Original Wiener moments and interval energies

## Optimal and stochastic control (22)

- [CONTROL_FOUNDATIONS_CHECKED.md](guides/CONTROL_FOUNDATIONS_CHECKED.md) — Controlled dynamical systems, observation models, and admissible trajectories (13.01–13.03)
- [CONTROL_OPERATOR_IMPULSIVE_CHECKED.md](guides/CONTROL_OPERATOR_IMPULSIVE_CHECKED.md) — Control-to-State Operators and Impulsive Open-Loop Controls (13.05, 13.06)
- [DIFFGAME_ISAACS_HJI_PMP_CHECKED.md](guides/DIFFGAME_ISAACS_HJI_PMP_CHECKED.md) — Differential Game Values, Isaacs Condition, HJI, and Maximum Principles (19.07–19.12)
- [EVOLUTION_PDE_CONTROL.md](guides/EVOLUTION_PDE_CONTROL.md) — Parabolic and Hyperbolic PDE Optimal Control (24.04 & 24.05)
- [HJB_AND_LQR.md](guides/HJB_AND_LQR.md) — Dynamic Programming, HJB Equations, LQR/Riccati Synthesis, and Linear System Structural Theory
- [LQ_RICCATI_STOCH_DG_CHECKED.md](guides/LQ_RICCATI_STOCH_DG_CHECKED.md) — Linear-Quadratic Differential Games, Coupled Riccati, and Stochastic Isaacs (19.13–19.16)
- [MFG_EXISTENCE_CONTROL_CHECKED.md](guides/MFG_EXISTENCE_CONTROL_CHECKED.md) — Continuous-State MFG Existence, Potential Games and Control (20.05–20.08, 20.13, 20.14)
- [MFG_HJB_MASTER_CHECKED.md](guides/MFG_HJB_MASTER_CHECKED.md) — Multidimensional Coupled HJB–FP, General MFRL, Master Equations, and Common-Noise MFGs
- [MPC_REACH_ROBUST_CHECKED.md](guides/MPC_REACH_ROBUST_CHECKED.md) — Model Predictive Control, Reachability/Viability, and Robust Control (13.29–13.31)
- [MULTIDIM_BSDE_FBSDE_SMP_CHECKED.md](guides/MULTIDIM_BSDE_FBSDE_SMP_CHECKED.md) — Multidimensional BSDEs, Coupled FBSDEs, and Stochastic Adjoint Equations (16.15, 16.16, 16.17)
- [MULTIDIM_STOCHASTIC_CONTROL_CHECKED.md](guides/MULTIDIM_STOCHASTIC_CONTROL_CHECKED.md) — Multidimensional Relaxed Controls, Feedback SDEs, and Viscosity DPP (16.07–16.09)
- [PENG_SMP_CHECKED.md](guides/PENG_SMP_CHECKED.md) — Peng's Multidimensional Second-Order Stochastic Maximum Principle (16.14)
- [PONTRYAGIN_CONTROL.md](guides/PONTRYAGIN_CONTROL.md) — Deterministic Optimal Control, Relaxation, and Pontryagin Theory
- [SECTION13_DPP_EXISTENCE_CHECKED.md](guides/SECTION13_DPP_EXISTENCE_CHECKED.md) — Section 13 Continuous-Time Infinite-Horizon Costs, Existence, and DPP (13.10, 13.11, 13.18)
- [SECTION13_PMP_CHECKED.md](guides/SECTION13_PMP_CHECKED.md) — Section 13 Pontryagin Maximum Principle, Adjoints, and Sufficiency (13.15–13.17)
- [SECTION16_HJB_VISCOSITY_CHECKED.md](guides/SECTION16_HJB_VISCOSITY_CHECKED.md) — Section 16 Multidimensional Stochastic HJB and Second-Order Viscosity (16.10–16.12)
- [SECTION16_ISHII_VERIFICATION_CHECKED.md](guides/SECTION16_ISHII_VERIFICATION_CHECKED.md) — Section 16: Unconditional Crandall–Ishii Lemma, Perron Existence, and Viscosity Verification (16.12–16.13)
- [SECTION16_LQ_RICCATI_LQG_CHECKED.md](guides/SECTION16_LQ_RICCATI_LQG_CHECKED.md) — Section 16.18–16.20: Stochastic LQ, Riccati Equations, and LQG Control
- [SOBOLEV_ELLIPTIC_CONTROL.md](guides/SOBOLEV_ELLIPTIC_CONTROL.md) — Concrete Sobolev elliptic control
- [SOBOLEV_FEM_CONTROL.md](guides/SOBOLEV_FEM_CONTROL.md) — Bounded-Domain Sobolev Elliptic PDEs, P1 Finite Elements, and Optimal Control
- [STOCHASTIC_CONTROL.md](guides/STOCHASTIC_CONTROL.md) — Stochastic Differential Inclusions and Stochastic Optimal Control
- [STOPPING_BANGBANG_NUMERICAL_CHECKED.md](guides/STOPPING_BANGBANG_NUMERICAL_CHECKED.md) — Optimal stopping, bang-bang control, and numerical optimal control (13.32–13.34)

## MDPs, reinforcement learning, and online learning (22)

- [CONTROLLED_POMDP_CHECKED.md](guides/CONTROLLED_POMDP_CHECKED.md) — Controlled Processes, State-Dependent Admissibility, and POMDP Filtering (4.01, 4.04, 4.05)
- [DRO_SMPC_POMDP_SWITCHING_CHECKED.md](guides/DRO_SMPC_POMDP_SWITCHING_CHECKED.md) — DRO, Stochastic MPC, Partial Observation, Switching & Nonstationary Online Learning (16.26–16.28, 12.19–12.20)
- [EXP3IX_CONTEXTUAL_LINEAR_CHECKED.md](guides/EXP3IX_CONTEXTUAL_LINEAR_CHECKED.md) — Implicit-Exploration Bandits, Contextual Bandits, and Linear Bandits (12.13, 12.14, 12.15)
- [FTRL_DUAL_AVG_CHECKED.md](guides/FTRL_DUAL_AVG_CHECKED.md) — Unbounded/Dynamic FTRL, Multiplayer Smooth-Game RVU, and Stochastic/Distributed Dual Averaging (11.10–11.12)
- [GENERAL_MDP_CHECKED.md](guides/GENERAL_MDP_CHECKED.md) — General Measurable-State Discounted Markov Decision Processes (14.02, 14.09, 14.19, 14.20)
- [LANGEVIN_AND_MFRL.md](guides/LANGEVIN_AND_MFRL.md) — Continuous-Time Langevin Diffusions, ULA Discretization Bias, and Entropy-Regularized Mean-Field Q-Learning
- [MARL_EXPL_OPP_SC_SELECT_CHECKED.md](guides/MARL_EXPL_OPP_SC_SELECT_CHECKED.md) — Section 18.19–18.24: Multi-Agent Exploration, Opponents, Sample Complexity, and Selection
- [MARL_GRAD_DOM_LI_NR_CCE_DEC_CHECKED.md](guides/MARL_GRAD_DOM_LI_NR_CCE_DEC_CHECKED.md) — MPG Gradient Domination, Last-Iterate Zero-Sum MG, No-Regret, Markov CCE, Decentralized MARL, and CTDE (18.13–18.18)
- [MARL_MD_OPT_EG_BR_PDL_CHECKED.md](guides/MARL_MD_OPT_EG_BR_PDL_CHECKED.md) — Multi-Agent PMD, Optimistic PO, Extragradient, Regularized BR, and PDL (18.08–18.12)
- [MEAN_FIELD_MIRROR_DESCENT.md](guides/MEAN_FIELD_MIRROR_DESCENT.md) — Constructed discounted mean-field mirror descent
- [MIRROR_METHODS.md](guides/MIRROR_METHODS.md) — Mirror method literature coverage
- [NONLINEAR_INVERSES.md](guides/NONLINEAR_INVERSES.md) — Nonlinear inverses and VI solution maps
- [PARAMFREE_SLEEPING_UCB_CHECKED.md](guides/PARAMFREE_SLEEPING_UCB_CHECKED.md) — Parameter-Free Online Learning, Sleeping Experts, and UCB (12.07–12.09)
- [REGRET_MATCHING_CHECKED.md](guides/REGRET_MATCHING_CHECKED.md) — Section 11 Checked Formalizations: Bandit & Discounted Regret Matching (11.05, 11.06, 11.08)
- [RISK_POMDP_AVGOPT_CHECKED.md](guides/RISK_POMDP_AVGOPT_CHECKED.md) — Risk-Sensitive MDPs, POMDPs, Belief Dynamics, and Average-Reward Optimality (14.34–14.37)
- [RL_EVAL_IS_MC_TD_CHECKED.md](guides/RL_EVAL_IS_MC_TD_CHECKED.md) — RL Policy Evaluation, Importance Sampling, Monte Carlo, and TD(0) (15.01–15.05)
- [RL_OFFLINE_PAC_REGRET_LB_CHECKED.md](guides/RL_OFFLINE_PAC_REGRET_LB_CHECKED.md) — Offline RL, Concentrability, Optimism, PAC-MDP, Regret, and Lower Bounds (15.24–15.29)
- [SECTION12_BANDITS_CHECKED.md](guides/SECTION12_BANDITS_CHECKED.md) — Thompson Sampling, KL-UCB, and High-Probability EXP3 (12.10–12.12)
- [SECTION12_OCO_CHECKED.md](guides/SECTION12_OCO_CHECKED.md) — General, Dynamic, and Adaptive Online Convex Optimization (12.01–12.03)
- [SECTION14_AVG_MPI_REG_CMDP_RMDP_CHECKED.md](guides/SECTION14_AVG_MPI_REG_CMDP_RMDP_CHECKED.md) — Section 14: Average-Reward, MPI, Entropy-Regularized, Constrained, and Robust MDPs (14.11, 14.23, 14.31, 14.32, 14.33)
- [SECTION15_RL_CHECKED.md](guides/SECTION15_RL_CHECKED.md) — Section 15.06–15.10: TD(λ), Projected Bellman, LFA, Q-Learning, and SARSA
- [STRONG_ADAPTIVE_EXP_ONS_CHECKED.md](guides/STRONG_ADAPTIVE_EXP_ONS_CHECKED.md) — Strongly Adaptive, Exp-Concave, and Online Newton Step (12.04–12.06)

## Games, stochastic & differential games, and MARL (23)

- [AVG_POSG_COOP_DEC_PERT_CHECKED.md](guides/AVG_POSG_COOP_DEC_PERT_CHECKED.md) — Average-Reward Stochastic Games, POSGs, Cooperative Teams, Dec-POMDPs, Approximation, and Perturbation Sensitivity (17.33–17.38)
- [BR_SWAP_CFR_CHECKED.md](guides/BR_SWAP_CFR_CHECKED.md) — Section 11 Checked Extensions: 11.01, 11.07, 11.09
- [COMMON_NOISE_MEAN_FIELD_GAMES.md](guides/COMMON_NOISE_MEAN_FIELD_GAMES.md) — A constructed original common-noise mean-field equilibrium
- [COOP_PE_APPROX_LEARN_BRIDGES_CHECKED.md](guides/COOP_PE_APPROX_LEARN_BRIDGES_CHECKED.md) — Cooperative, Pursuit–Evasion, Approximation & HJ Bridges (19.17–19.20, 26.18–26.19)
- [DIFFERENTIAL_GAME_FOUNDATIONS_CHECKED.md](guides/DIFFERENTIAL_GAME_FOUNDATIONS_CHECKED.md) — Differential Game Foundations (19.01–19.06)
- [EXTENSIVE_KUHN_CHECKED.md](guides/EXTENSIVE_KUHN_CHECKED.md) — General Extensive-Form Games and Aumann–Kuhn Equivalence (10.11, 10.12, 10.13)
- [EXTENSIVE_REFINEMENTS_CHECKED.md](guides/EXTENSIVE_REFINEMENTS_CHECKED.md) — Extensive-Form Refinements (10.14–10.16) — Checked
- [FICTITIOUS_PLAY_CHECKED.md](guides/FICTITIOUS_PLAY_CHECKED.md) — Quantitative, Stochastic, and Mirror-Map Smooth Fictitious Play (11.02–11.04)
- [FINITE_POTENTIAL_GAMES.md](guides/FINITE_POTENTIAL_GAMES.md) — Finite potential mean-field games and occupancy planning
- [FIRST_ORDER_MEAN_FIELD_GAMES.md](guides/FIRST_ORDER_MEAN_FIELD_GAMES.md) — Constructed first-order mean-field games and master values
- [GENERAL_MARKOV_GAME_CHECKED.md](guides/GENERAL_MARKOV_GAME_CHECKED.md) — General Measurable Multi-Player Stochastic Games (17.01–17.04)
- [LEARNING_IN_GAMES.md](guides/LEARNING_IN_GAMES.md) — Learning in Games (11.01–11.27)
- [MARKOV_GAME_BR_NASH_CHECKED.md](guides/MARKOV_GAME_BR_NASH_CHECKED.md) — Best-Response Operators, Induced MDPs, and Policy-Space Nash (17.10–17.12)
- [MEAN_FIELD_FICTITIOUS_PLAY.md](guides/MEAN_FIELD_FICTITIOUS_PLAY.md) — Actual weighted discounted mean-field fictitious play
- [MECHANISM_AUCTION_SENSITIVITY_CHECKED.md](guides/MECHANISM_AUCTION_SENSITIVITY_CHECKED.md) — Mechanism Design, Auction Theory, and Equilibrium Sensitivity (10.24–10.26)
- [PDE_NASH_GAMES.md](guides/PDE_NASH_GAMES.md) — Constructed weak and Sobolev PDE Nash games
- [POTENTIAL_JKO.md](guides/POTENTIAL_JKO.md) — Constructed and unique potential-energy JKO minimizers
- [REPLICATOR_WEAK_CHECKED.md](guides/REPLICATOR_WEAK_CHECKED.md) — Multidimensional Stochastic Replicator Dynamics & Weak–Strong Equivalence (11.20, 16.05)
- [STACKELBERG_BILEVEL_POS_CHECKED.md](guides/STACKELBERG_BILEVEL_POS_CHECKED.md) — Stackelberg Games, Bilevel Reformulations, and Price of Stability (10.09, 10.10, 10.22)
- [STATIC_GAMES.md](guides/STATIC_GAMES.md) — Static Game Theory Modules (10.02, 10.05–10.26)
- [STOCH_TIME_EVOL_VI_CHECKED.md](guides/STOCH_TIME_EVOL_VI_CHECKED.md) — Stochastic, Time-Dependent, and Evolutionary Variational Inequalities (7.06–7.08)
- [SUPERMODULAR_CONGESTION_CHECKED.md](guides/SUPERMODULAR_CONGESTION_CHECKED.md) — Supermodular Games, Strategic Substitutes, and Weighted Congestion (10.17–10.19)
- [WARDROP_POA_CHECKED.md](guides/WARDROP_POA_CHECKED.md) — Extended Wardrop Equilibria, Smoothness Extensions, and PoA (10.20, 10.21, 10.23)

## Optimal transport, mean-field games, and PDEs (22)

- [ANCHORED_WASSERSTEIN.md](guides/ANCHORED_WASSERSTEIN.md) — Constructed anchored Wasserstein geometry and discrete JKO inequalities
- [COUNTABLE_COUPLING_GLUING.md](guides/COUNTABLE_COUPLING_GLUING.md) — Actual countable gluing of adjacent probability couplings
- [FREE_ENERGY_FOKKER_PLANCK.md](guides/FREE_ENERGY_FOKKER_PLANCK.md) — Extended Free Energy, Free-Energy JKO Scheme, and Multidimensional Fokker–Planck Theory (23.12, 23.13, 23.17)
- [LAW_DEPENDENT_MFG.md](guides/LAW_DEPENDENT_MFG.md) — Finite mean-field games with law-dependent transitions
- [MFG_DYNAMICS_LEARNING_CHECKED.md](guides/MFG_DYNAMICS_LEARNING_CHECKED.md) — McKean–Vlasov Dynamics, Propagation of Chaos and Continuous-State Mean-Field Learning (20.01–20.03, 20.16, 20.17)
- [MFG_GENERAL_CHECKED.md](guides/MFG_GENERAL_CHECKED.md) — General Mean-Field Games and Lions Calculus (20.09, 20.10, 20.12, 20.20, 20.21)
- [MULTIDIM_LANGEVIN_CHECKED.md](guides/MULTIDIM_LANGEVIN_CHECKED.md) — Multidimensional Nonquadratic Langevin Diffusions, Gibbs Invariance, and ULA Bias (23.18, 23.19)
- [PDE_FRONTIER_CHECKED.md](guides/PDE_FRONTIER_CHECKED.md) — Section 24 PDE-Constrained Control Frontier (Checked)
- [SAMPLED_LAWS_AND_GLUING.md](guides/SAMPLED_LAWS_AND_GLUING.md) — Sampled coordinate laws and transport gluing
- [SCHRODINGER_BRIDGES.md](guides/SCHRODINGER_BRIDGES.md) — Constructed finite native Schrödinger bridges
- [SINKHORN.md](guides/SINKHORN.md) — Actual finite Sinkhorn scaling and convergence
- [SOBOLEV_STATE_CONSTRAINTS.md](guides/SOBOLEV_STATE_CONSTRAINTS.md) — Physical Sobolev state moments and multipliers
- [TWO_CELL_MATERIAL_DESIGN.md](guides/TWO_CELL_MATERIAL_DESIGN.md) — Physical two-cell material design
- [WASSERSTEIN_BARYCENTERS.md](guides/WASSERSTEIN_BARYCENTERS.md) — Actual compact-state Wasserstein barycenters
- [WASSERSTEIN_FLOWS_CHECKED.md](guides/WASSERSTEIN_FLOWS_CHECKED.md) — Wasserstein Gradient Flows, Barycenters, and Multidimensional Brenier Theory (23.05, 23.10, 23.14–23.16)
- [WASSERSTEIN_GENERAL.md](guides/WASSERSTEIN_GENERAL.md) — General Wasserstein Metrics, Polish Kantorovich Duality, Geodesics, and Displacement Convexity
- [WASSERSTEIN_GLUING.md](guides/WASSERSTEIN_GLUING.md) — Measure coupling gluing and Wasserstein-1 triangles
- [WASSERSTEIN_ONE.md](guides/WASSERSTEIN_ONE.md) — A genuine finite-first-moment W1 metric
- [WASSERSTEIN_ONE_COMPLETENESS.md](guides/WASSERSTEIN_ONE_COMPLETENESS.md) — Constructed transport limits and W1 completeness
- [WASSERSTEIN_ROBUST.md](guides/WASSERSTEIN_ROBUST.md) — Attained finite Wasserstein robust optimization
- [WASSERSTEIN_TWO.md](guides/WASSERSTEIN_TWO.md) — Quadratic transport and extended W2 geometry
- [WASSERSTEIN_TWO_COMPLETENESS.md](guides/WASSERSTEIN_TWO_COMPLETENESS.md) — Constructed quadratic transport limits and W2 completeness

## Systems, IQCs, LMIs, and cross-field bridges (18)

- [CROSS_FIELD_SEC18_26_CHECKED.md](guides/CROSS_FIELD_SEC18_26_CHECKED.md) — Section 18.25 and 26.02–26.07: Continuous-Time Limits and Cross-Field Equilibrium Bridges
- [DET_KERNEL_BRIDGE_CHECKED.md](guides/DET_KERNEL_BRIDGE_CHECKED.md) — Deterministic Control and Controlled Transition Kernels (26.08)
- [EG_STOCH_FB_LYAP_PHYS_CHECKED.md](guides/EG_STOCH_FB_LYAP_PHYS_CHECKED.md) — Extragradient, Stochastic, Feedback, Automated Lyapunov, and Physical Systems (25.17–25.21)
- [FINAL_WAVE_CROSS_FIELD_CHECKED.md](guides/FINAL_WAVE_CROSS_FIELD_CHECKED.md) — Cross-Field Equivalences, ForMathlib Staging, and Regression (26.20–26.22, 27.04, 27.21)
- [FOSTER_LYAPUNOV.md](guides/FOSTER_LYAPUNOV.md) — Invariant probabilities from original kernel drift
- [GOVERNANCE_AND_ASSUMPTION_LEDGER.md](guides/GOVERNANCE_AND_ASSUMPTION_LEDGER.md) — Governance, Taxonomy, Scope, and Assumption Ledger (27.13, 27.15, 27.16, 27.22)
- [LMI_ROBUST_ALG_IQC_CHECKED.md](guides/LMI_ROBUST_ALG_IQC_CHECKED.md) — LMIs, Robust Stability, and Algorithm IQC Certificates (25.12–25.16)
- [LTI_LYAP_DISSIPATIVITY_CHECKED.md](guides/LTI_LYAP_DISSIPATIVITY_CHECKED.md) — General LTI Systems, Stability, Lyapunov Equations, and Dissipativity (25.01–25.05)
- [MARKOV_BELLMAN_BRIDGE.md](guides/MARKOV_BELLMAN_BRIDGE.md) — Section 26.12 Bridge: Markov Best Responses and Bellman Optimality
- [MULTIDIM_WIENER_SDE.md](guides/MULTIDIM_WIENER_SDE.md) — Multidimensional Wiener Calculus, Nonautonomous SDEs, and Euler–Maruyama (4.20, 4.21, 4.23–4.25)
- [PASSIVITY_SMALLGAIN_IQC_KYP_CHECKED.md](guides/PASSIVITY_SMALLGAIN_IQC_KYP_CHECKED.md) — Passivity, Small-Gain, Circle Criterion, IQC, and KYP Lemma (25.06–25.11)
- [SECTION26_BRIDGES_CHECKED.md](guides/SECTION26_BRIDGES_CHECKED.md) — Section 26 Cross-Field Bridges (26.01, 26.10, 26.11)
- [SECTION27_TAXONOMIES_CERTS_CHECKED.md](guides/SECTION27_TAXONOMIES_CERTS_CHECKED.md) — Section 27 Taxonomies, Dependency Graphs, and Reusable Certificates (27.11, 27.12, 27.14, 27.19, 27.23)
- [SECTION27_UNIFICATION_CHECKED.md](guides/SECTION27_UNIFICATION_CHECKED.md) — Foundational Unification: Cost–Reward, Probability, and Information Interfaces (27.05–27.07)
- [SEPARATION_EXAMPLES_CHECKED.md](guides/SEPARATION_EXAMPLES_CHECKED.md) — Separation principles and checked cross-field examples (27.08–27.10, 27.17)
- [UNIFICATION_SEC26_BRIDGES_CHECKED.md](guides/UNIFICATION_SEC26_BRIDGES_CHECKED.md) — Section 26 Cross-Field Unification Bridges (26.09, 26.13–26.17)
- [WIENER_DISSIPATIVE.md](guides/WIENER_DISSIPATIVE.md) — Actual nonlinear dissipative Wiener dynamics
- [WIENER_LYAPUNOV.md](guides/WIENER_LYAPUNOV.md) — Generator Lyapunov criteria on the original Wiener probability

## Other guides & audits (43)

- [BROWNIAN_MOTION.md](guides/BROWNIAN_MOTION.md) — Constructed real Brownian motion and Wiener probability
- [COERCIVE_JKO.md](guides/COERCIVE_JKO.md) — Actual JKO minimizers from original energy coercivity
- [COMPACT_JKO.md](guides/COMPACT_JKO.md) — Actual compact-state JKO minimizers for general energies
- [CONVEX_FRONTIER.md](guides/CONVEX_FRONTIER.md) — Convex Optimization Frontier: Interior-Point, Adaptive/Accelerated, Cutting-Plane, and Robust Optimization
- [CRANDALL_LIGGETT.md](guides/CRANDALL_LIGGETT.md) — Constructed maximal-monotone contraction semigroups
- [DECISION_PROCESSES.md](guides/DECISION_PROCESSES.md) — Decision processes, control, and stochastic games
- [DOMAIN_IMPORT_GUIDES.md](guides/DOMAIN_IMPORT_GUIDES.md) — Domain-Specific Researcher Import Guides (27.18)
- [ENTROPIC_TRANSPORT.md](guides/ENTROPIC_TRANSPORT.md) — Finite entropic transport and regularization bias
- [EXTENDED_JKO.md](guides/EXTENDED_JKO.md) — Actual extended-energy potential JKO minimizers
- [FINITE_IRREDUCIBLE_POISSON.md](guides/FINITE_IRREDUCIBLE_POISSON.md) — Original finite irreducibility, Poisson solutions and sampled averages
- [FINITE_KANTOROVICH.md](guides/FINITE_KANTOROVICH.md) — Finite Kantorovich dual attainment
- [FINITE_PRIMITIVE_MIXING.md](guides/FINITE_PRIMITIVE_MIXING.md) — Native finite-chain irreducibility and mixing through powers
- [FINITE_TRANSPORT.md](guides/FINITE_TRANSPORT.md) — Finite optimal transport: existence, gluing and value stability
- [FRANK_WOLFE.md](guides/FRANK_WOLFE.md) — Constructed Frank–Wolfe variants
- [GALERKIN_OPTIMIZATION.md](guides/GALERKIN_OPTIMIZATION.md) — Uniform optimization of actual weak Galerkin controls
- [GAUSSIAN_BRENIER.md](guides/GAUSSIAN_BRENIER.md) — Original native real Gaussian Brenier transport
- [GENERAL_ENTROPIC_DRO.md](guides/GENERAL_ENTROPIC_DRO.md) — General-Space Entropic Optimal Transport, Sinkhorn Scaling, Schrödinger Bridges, and Wasserstein DRO
- [GENERAL_MAPG_CHECKED.md](guides/GENERAL_MAPG_CHECKED.md) — General-State Multi-Agent Policy Gradients (18.05)
- [GENERAL_MPE_EXISTENCE_CHECKED.md](guides/GENERAL_MPE_EXISTENCE_CHECKED.md) — General-Sum Markov Perfect Equilibria (17.13, 17.14, 17.15, 17.21)
- [GENERAL_POLICIES_CORRELATED_CHECKED.md](guides/GENERAL_POLICIES_CORRELATED_CHECKED.md) — General stochastic game policies, correlated equilibria, transitions, and values (17.05–17.08)
- [GENERAL_Q_CE_CCE_GAP_MPG_CHECKED.md](guides/GENERAL_Q_CE_CCE_GAP_MPG_CHECKED.md) — Action-Value Functions, Dynamic CE/CCE, Policy-Space Nash Gap, and General MPG (17.09–17.27)
- [GNE_SHARED_VE_CHECKED.md](guides/GNE_SHARED_VE_CHECKED.md) — Generalized Nash Equilibria, Shared-Constraint Dynamics, and Variational Equilibria (10.06–10.08)
- [GRAPH_SPECTRAL_CHECKED.md](guides/GRAPH_SPECTRAL_CHECKED.md) — Graph Models, Laplacian Spectral Theory, and Markovian Switching (21.01–21.03)
- [HILBERT_DERIVATIVES.md](guides/HILBERT_DERIVATIVES.md) — Integral velocities of Hilbert-valued Lipschitz curves
- [INEXACT_UNIVERSAL_CHECKED.md](guides/INEXACT_UNIVERSAL_CHECKED.md) — Inexact Proximal Point, Operator Splitting, Adaptive Restart, Bregman Acceleration, and Universal Fast Gradients
- [INTERVAL_SHAPE_OPTIMIZATION.md](guides/INTERVAL_SHAPE_OPTIMIZATION.md) — A constructed physical Poisson shape optimum
- [KALMAN_RISK_REACH_ERG_CHECKED.md](guides/KALMAN_RISK_REACH_ERG_CHECKED.md) — Kalman–Bucy Filtering, Separation, Risk-Sensitive, Reachability, and Ergodic Control (16.21–16.25)
- [LINEARIZATION.md](guides/LINEARIZATION.md) — Nonlinear fixed-point stability from the derivative
- [LINEAR_STABILITY.md](guides/LINEAR_STABILITY.md) — Spectral-radius stability for actual linear iterations
- [LIONS_DERIVATIVES.md](guides/LIONS_DERIVATIVES.md) — Actual real law lifts and Lions derivatives
- [MCKEAN_VLASOV.md](guides/MCKEAN_VLASOV.md) — Actual discrete McKean–Vlasov laws
- [NONSMOOTH_CALCULUS_CHECKED.md](guides/NONSMOOTH_CALCULUS_CHECKED.md) — Section 2 Checked Nonsmooth Calculus, Weak-Star Limiting Calculus, and Measurable Correspondences
- [NONSMOOTH_KKT_MOREAU_CHECKED.md](guides/NONSMOOTH_KKT_MOREAU_CHECKED.md) — Nonsmooth KKT Theory, Constraint Qualifications, and Extended-Real Moreau Stationarity
- [P2_FORMALIZATION.md](guides/P2_FORMALIZATION.md) — P2 formalization: scope, dependencies, and results
- [PL_QUADRATIC_GROWTH.md](guides/PL_QUADRATIC_GROWTH.md) — Constructed PL minima and distance bounds
- [PMD_AC_2TS_ENT_TRPO_CHECKED.md](guides/PMD_AC_2TS_ENT_TRPO_CHECKED.md) — Policy Mirror Descent, Actor–Critic, Two-Timescale AC, Entropy-Regularized PO, and TRPO (15.17, 15.20–15.23)
- [POLISH_TRANSPORT.md](guides/POLISH_TRANSPORT.md) — Weak compactness and constructed optimal measure couplings
- [SECTION15_QL_REINFORCE_NPG_FISHER_CHECKED.md](guides/SECTION15_QL_REINFORCE_NPG_FISHER_CHECKED.md) — Section 15 Checked Formalization: Q-Learning, REINFORCE, NPG, and Fisher Geometry
- [SECTION16_FOUNDATIONS_CHECKED.md](guides/SECTION16_FOUNDATIONS_CHECKED.md) — Section 16.01–16.03 Checked Foundations
- [SECTION18_QL_NPG_AC_CHECKED.md](guides/SECTION18_QL_NPG_AC_CHECKED.md) — Section 18 Checked Formalization: Multi-Agent Q-Learning, NPG, and Actor–Critic
- [STATIC_INFINITE_CHECKED.md](guides/STATIC_INFINITE_CHECKED.md) — Infinite-Dimensional Static Games, General CE/CCE, and Continuous Bayesian Games (10.02, 10.03, 10.05)
- [STOCHASTIC_OPTIMIZATION.md](guides/STOCHASTIC_OPTIMIZATION.md) — Stochastic optimization convergence theory
- [ZEROSUM_STOCHASTIC_CHECKED.md](guides/ZEROSUM_STOCHASTIC_CHECKED.md) — General Zero-Sum Stochastic Games (17.17–17.19)
