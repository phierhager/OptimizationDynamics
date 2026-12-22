# Domain-Specific Researcher Import Guides (`27.18`)

This guide gives researchers targeted, narrow Lean imports across the unified `OptimizationDynamics`
codebase so you can pull in the exact theorems you need without importing `OptimizationDynamics.All`
(`1090` lines on `c55897e`). All imports assume the pinned toolchain (`leanprover/lean4:v4.34.1`,
`mathlib4 @ v4.34.1`, and `fixed-point-theorems-lean4 @ d9c3aba7340f21a13df59c61d92bfe9622e40da2`
in `lakefile.lean`).

Paths verified against P0+P1 HEAD `c55897e` (`301 Checked, 26 Partial, 308 Unassessed`) and the
companion P2 branch `749526e` (`codex/p2-formalization`, `147` P2-only Lean modules covering Sections
`20`, `23`, and `24`, queued for Batch 35 sync).

> [!TIP]
> Prefer importing specific leaf modules over top-level umbrella modules (`ConvexOptimization`,
> `GameDynamics`, `Control`, `Monotone`, `OnlineLearning`, `DistributedOptimization`,
> `StochasticApproximation`, `Complexity`). Every library module is compiled with
> `autoImplicit = false`, `relaxedAutoImplicit = false`, and `weak.linter.mathlibStandardSet = true`.

## 1. Convex, Conic, and Nonconvex Optimization

| Goal | Import (after `OptimizationDynamics.`) | Key scope |
| --- | --- | --- |
| Proximal operators, Moreau envelopes, Fenchel duality | `Prox.Basic`, `Prox.FenchelConjugate`, `Prox.FenchelRockafellar`, `Prox.Convex` | Real Hilbert / Banach spaces |
| Infinite-dimensional conic & Lagrange duality | `Convex.ConicDuality`, `Convex.InfiniteConicDuality`, `Convex.ConicBarriers`, `Prox.InfiniteLagrangeMultipliers` | Arbitrary cones, Slater conditions |
| Linear, SOCP, IPM, cutting-plane, robust/DRO | `Convex.LinearProgramming`, `Convex.SecondOrderCone`, `Convex.InteriorPoint`, `Convex.CentralPath`, `Convex.CuttingPlane`, `Convex.RobustOptimization`, `Convex.RobustSDPAndAARC`, `Convex.GeneralWassersteinDRO` | Exact duality, central path, robust reformulations |
| Weakly convex, DC, MM, second-order stationarity | `Nonconvex.WeaklyConvexAndMoreau`, `Nonconvex.ERealMoreau`, `Nonconvex.DCAGeneral`, `Nonconvex.NonsmoothSecondOrder`, `Nonconvex.SecondOrderStationarity`, `Nonconvex.GeneralCriticality` | Limiting/Clarke/Fréchet criticality |
| Stochastic nonconvex / MM / bilevel | `Nonconvex.DavisDrusvyatskiyStochastic`, `Nonconvex.StochasticMM`, `Nonconvex.BilevelAndImplicitDiff` | Real normed/Hilbert spaces |
| Nonconvex subdifferential inclusion bridge (`26.01`) | See [`SECTION26_BRIDGES_CHECKED.md`](SECTION26_BRIDGES_CHECKED.md) | Connects `Prox/`, `Nonconvex/`, and `VI/` |

## 2. Monotone Operators and Variational Inequalities

| Goal | Import (after `OptimizationDynamics.`) | Key scope |
| --- | --- | --- |
| Operator classes (monotone, strongly monotone, cocoercive, weak Minty) | `Operator.Basic` | Dual-valued `F : E → StrongDual ℝ E` on real normed spaces |
| Stampacchia/Minty VIs, gap functions, error bounds | `VI.Basic`, `VI.Gap`, `VI.ErrorBounds`, `VI.NaturalResidual`, `VI.NormalCone`, `VI.NormalConeCharacterization` | Real normed / Hilbert spaces |
| Existence (Minty, coercivity, pseudomonotone, weak) | `VI.Existence`, `VI.CoerciveExistence`, `VI.BrezisPseudomonotone`, `VI.Pseudomonotone`, `VI.WeakExistence`, `VI.TopologicalExistence`, `VI.LpMinty` | Reflexive Banach & Hilbert spaces |
| Sensitivity, Mosco convergence, Robinson regularity | `VI.Perturbation`, `VI.Uniqueness`, `VI.Complementarity`, `VI.KKT`, `Game.EquilibriumSensitivityAdvanced` | Parametric stability without global strong monotonicity |
| Exact vs `ε`-approximate separation (`27.10`) | `VI.ApproxSolutionSeparation` | Normed VIs, `GeneralMDP`, and `GeneralZeroSumGame` |

## 3. Probability, Markov Chains, and Martingales

| Goal | Import (after `OptimizationDynamics.`) | Key scope |
| --- | --- | --- |
| Controlled kernels & Ionescu–Tulcea trajectories | `Probability.ControlledProcess`, `Probability.StateActionProcess`, `Probability.ControlledObservation` | Arbitrary measurable `(S, A, O)` and standard Borel beliefs |
| Finite-vector ↔ Mathlib `PMF` / `Kernel` bridge | `Probability.FiniteControlledProcess`, `Probability.FiniteKernel`, `Probability.FiniteKernelInvariant`, `Probability.FiniteHistory` | Exact Bochner integral & invariance agreement |
| Finite invariant laws, Green/Poisson, TV mixing | `Probability.FiniteMarkovKernel`, `Probability.FiniteInvariant`, `Probability.FinitePoisson`, `Convergence.MarkovChain.Mixing`, `Convergence.MarkovChain.Ergodic` | Doeblin minorization & finite bias bounds |
| Measurable-state Harris ergodicity & Wasserstein | `Convergence.MarkovChain.HarrisMixing`, `Convergence.MarkovChain.HarrisErgodic`, `Convergence.MarkovChain.HarrisConcentration`, `Convergence.MarkovChain.HarrisWasserstein` | Foster–Lyapunov drift + petite sets (no Feller needed) |
| Martingale concentration & CLT | `Convergence.MarkovChain.Freedman`, `Convergence.MarkovChain.Bernstein`, `Convergence.MarkovChain.CentralLimit`, `Convergence.MarkovChain.Concentration` | Also see [`MARTINGALE_CONCENTRATION_CHECKED.md`](MARTINGALE_CONCENTRATION_CHECKED.md) |

## 4. Markov Decision Processes and Reinforcement Learning

Use the `DecisionProcess.General.*` family for arbitrary measurable state spaces `S` and Polish
Borel action spaces `A`; use `DecisionProcess.Finite.*` only when you need explicit simplex
vectors or matrix resolvents.

| Goal | Import (after `OptimizationDynamics.`) | Key scope |
| --- | --- | --- |
| General measurable MDP & Ionescu–Tulcea return | `DecisionProcess.General.Basic`, `DecisionProcess.General.BoundedMeasurable`, `DecisionProcess.General.HistoryAndTrajectory`, `DecisionProcess.General.KernelsAndPolicies` | State-dependent compact Effros-measurable `admissible s` |
| Bellman contraction, `Q`-values, weighted norms | `DecisionProcess.General.Bellman`, `DecisionProcess.General.ActionValue`, `DecisionProcess.General.WeightedBellman`, `DecisionProcess.General.FiniteHorizonValues` | Carathéodory & Feller regimes |
| Value iteration, `Q`-iteration, Howard PI | `DecisionProcess.General.ValueIteration`, `DecisionProcess.General.PolicyIteration`, `DecisionProcess.General.ApproxDP` | Geometric rates, residual certificates, TD `L²` projection |
| Occupancy LP & strong duality (`14.27`–`14.28`) | `DecisionProcess.General.OccupancyFlow`, `DecisionProcess.General.LinearProgramming`, `DecisionProcess.General.PerformanceDifference`, `DecisionProcess.General.Sufficiency` | Zero duality gap & complementary slackness |
| Policy gradient & global NPG (`15.13`, `15.18`, `15.19`) | `DecisionProcess.General.PolicyGradient`, `DecisionProcess.General.PolicyGradientDomination`, `DecisionProcess.General.GlobalPolicyOptimization` | Discounted & average-cost PG, `O(1/T)` and linear entropy-NPG |
| Dual-clock separation (`27.08`) | `DecisionProcess.General.TimeSeparation` | Environment visitation time `t` vs algorithm sweep `k` |
| Finite-state MDP & RL baseline | `DecisionProcess.Finite.Basic`, `DecisionProcess.Finite.OccupancyPolicy`, `DecisionProcess.Finite.HistoryOptimality`, `Convergence.DecisionProcess.ValueIteration`, `Convergence.DecisionProcess.QIteration`, `Convergence.DecisionProcess.PolicyIteration` | Simplex / finite-state specialization (see [`DECISION_PROCESSES.md`](DECISION_PROCESSES.md)) |

## 5. Optimal Control and Stochastic Control

| Goal | Import (after `OptimizationDynamics.`) | Key scope |
| --- | --- | --- |
| General systems, observation models, admissible trajectories (`13.01`–`13.03`) | `OptimalControl.GeneralSystem`, `OptimalControl.ObservationModel`, `OptimalControl.AdmissibleTrajectories` | Ordered time `T`, Banach Carathéodory, POMDP garbling, relaxed controls |
| Open-loop, viability, feedback, Bolza/Mayer/Lagrange (`13.04`, `13.07`, `13.09`) | `OptimalControl.OpenLoop`, `OptimalControl.ConstrainedViability`, `OptimalControl.FeedbackPolicies`, `OptimalControl.FiniteHorizonCost` | Hilbert/Banach invariance, Filippov control synthesis, feedback = open-loop value |
| Relaxed controls, Filippov–Cesari, variations (`13.12`–`13.14`) | `OptimalControl.FilippovCesari`, `OptimalControl.Relaxed`, `OptimalControl.Variations`, `OptimalControl.MeasureAdjoint` | Young measures & needle/switching-time variations |
| Pontryagin maximum principle & HJB / LQR | `OptimalControl.Pontryagin`, `OptimalControl.ConstrainedPontryagin`, `OptimalControl.HJB`, `OptimalControl.HJBComparison`, `OptimalControl.HJBEquivalence`, `OptimalControl.LQR`, `OptimalControl.InfiniteHorizonLQR`, `OptimalControl.RiccatiOperators` | Deterministic continuous-time optimality |
| Stochastic control, Itô, Dynkin, BSDE/FBSDE | `OptimalControl.Stochastic.ControlledSDE`, `OptimalControl.Stochastic.AdmissibleControl`, `OptimalControl.Stochastic.DynamicProgramming`, `OptimalControl.Stochastic.GeneratorHJB`, `OptimalControl.Stochastic.MultidimGenerator`, `OptimalControl.Stochastic.MultidimHJB`, `OptimalControl.Stochastic.MultidimViscosity`, `OptimalControl.Stochastic.BSDEExistence`, `OptimalControl.Stochastic.FBSDEContraction`, `OptimalControl.Stochastic.MaximumPrinciple` | Note: `16.07–16.09`, `16.12–16.17` remain `Partial` on `c55897e` |

## 6. Games, Learning in Games, and Stochastic Games

| Goal | Import (after `OptimizationDynamics.`) | Key scope |
| --- | --- | --- |
| Static, continuous, Bayesian, mechanism design | `Game.Basic`, `Game.Equilibrium`, `Game.NashExistence`, `Game.ContinuousExistence`, `Game.StaticExistenceInfinite`, `Game.Potential`, `Game.Supermodular`, `Game.MechanismAndAuction`, `Game.Stackelberg` | General player/action types; see [`STATIC_GAMES.md`](STATIC_GAMES.md) |
| Extensive-form, PBE, trembling-hand, refinements | `Game.ExtensiveForm`, `Game.PerfectBayesian`, `Game.TremblingHand`, `Game.CorrelatedEquilibrium`, `Game.CorrelatedInfinite` | See [`EXTENSIVE_KUHN_CHECKED.md`](EXTENSIVE_KUHN_CHECKED.md), [`EXTENSIVE_REFINEMENTS_CHECKED.md`](EXTENSIVE_REFINEMENTS_CHECKED.md) |
| Congestion, Wardrop, smoothness, PoA/PoS | `Game.CongestionAndEfficiency`, `Game.WardropExtended`, `Game.SmoothnessExtensions` | See [`WARDROP_POA_CHECKED.md`](WARDROP_POA_CHECKED.md), [`STACKELBERG_BILEVEL_POS_CHECKED.md`](STACKELBERG_BILEVEL_POS_CHECKED.md) |
| Regret matching, CFR+, swap regret, fictitious play | `Convergence.Game.CounterfactualRegret`, `Convergence.Game.CFRPlus`, `Convergence.Game.FastSwapRegret`, `Convergence.Game.BanditRegretMatching`, `Convergence.Game.BestResponseInclusion`, `Convergence.Game.EvolutionaryDynamics` | See [`LEARNING_IN_GAMES.md`](LEARNING_IN_GAMES.md), [`REGRET_MATCHING_CHECKED.md`](REGRET_MATCHING_CHECKED.md), [`BR_SWAP_CFR_CHECKED.md`](BR_SWAP_CFR_CHECKED.md) |
| General measurable-state stochastic games (`17.01`–`17.25`) | `Game.Stochastic.GeneralMarkovGame`, `Game.Stochastic.GeneralTransitionsAndValues`, `Game.Stochastic.GeneralPoliciesAndCorrelated`, `Game.Stochastic.BestResponseNash`, `Game.Stochastic.GeneralMPEExistence`, `Game.Stochastic.MarkovBellmanBridge`, `Game.Stochastic.ZeroSumGeneral`, `Game.Stochastic.ZeroSumGeneralValue`, `Game.Stochastic.ZeroSumGeneralApprox` | Arbitrary measurable `S`, compact metric Borel actions |
| Multi-agent policy gradient (`18.05`) | `Game.Stochastic.GeneralPolicyGradient`, `Game.Stochastic.GeneralMAPGConvergence` | Markov potential games & zero-sum PEG/MWU |
| Existence vs convergence separation (`27.09`) | `Game.Stochastic.ExistenceConvergenceSeparation` | MDPs, 2D skew-rotation VI, zero-sum games, Fink equilibria |

## 7. Distributed Optimization and Stochastic Approximation

| Goal | Import (after `OptimizationDynamics.`) | Key scope |
| --- | --- | --- |
| Graph topologies, spectral gaps, Byzantine, quantization | `Distributed.CommunicationGraph`, `Distributed.DirectedWeightBalanced`, `Distributed.TimeVaryingGraph`, `Distributed.LaplacianCheeger`, `Distributed.ByzantineAggregators`, `Distributed.Quantization`, `Distributed.SignedHypergraphLaplacian` | Arbitrary finite agent sets |
| Stochastic optimization & SA (`ExpectedSGD`, `Adam`, Markovian SA) | `Convergence.StochasticOptimization.ExpectedSGD`, `Convergence.StochasticOptimization.HighProbabilitySGD`, `Convergence.StochasticOptimization.BiasedSGD`, `Convergence.StochasticOptimization.MarkovianSA`, `Convergence.StochasticOptimization.AsynchronousSA`, `Convergence.StochasticOptimization.AdaGradRMSProp`, `Convergence.StochasticOptimization.Adam`, `Convergence.StochasticOptimization.AsymptoticNormality` | Real Hilbert spaces; martingale/Markov noise |
| Lower bounds & oracle models | `LowerBound.OneQuery`, `LowerBound.QuadraticChain`, `Oracle.ApproxMin`, `Oracle.LinearSpan` | Linear-span & one-query bounds |

## 8. Unification and Cross-Field Regression Examples

| Goal | Import (after `OptimizationDynamics.`) | Key scope |
| --- | --- | --- |
| Cost–reward sign duality (`27.05`) | `Unification.CostRewardBridge` | `GeneralMDP`, `Game`, `GeneralZeroSumGame`, `OptimalControl.bolzaCost` |
| Finite ↔ measurable probability (`27.06`) | `Unification.ProbabilityInterfaces` | `simplexToProbabilityMeasure`, Borel `ProbabilityMeasure → Kernel` |
| Information structures (`27.07`) | `Unification.InformationStructures` | `InfoStructure`, `InfoAdaptedPolicy`, Blackwell lift, POMDP bridge |
| Cross-field regression examples (`27.17`) | `OptimizationDynamicsTest.CrossFieldExamplesChecked` | VI, ODE, continuous-state MDP, finite-PMF, and `#print axioms` |

## 9. P2 Modules: Mean-Field Games, PDEs, and Optimal Transport (`749526e`)

The following `147` P2-only modules reside on `codex/p2-formalization` (`749526e`) and are slated for
integration into `codex/p0-p1-p2-formalization` in Batch 35 (`#453`):

- **Mean-Field Games (Section `20`, `23/23 Checked` on P2):**
  `Game.MeanField.ContinuousStateMFG`, `ContinuousStateMFGEquilibrium`, `CoupledHJBFokkerPlanck`,
  `GeneralApproxNash`, `GeneralCommonNoiseMFG`, `GeneralEmpiricalConvergence`,
  `GeneralMasterEquation`, `HilbertLions`, `LasryLionsMonotonicity`, `McKeanVlasovChaos`,
  `McKeanVlasovFlow`, `McKeanVlasovStability`, `VariationalMFG`, `WassersteinDifferentiability`.
- **Optimal Transport & Entropic OT (Section `23`, `23/23 Checked` on P2):**
  `Transport.GeneralEntropicOT`, `GeneralSchrodingerBridge`, `GeneralSinkhorn`,
  `GeneralWassersteinDRO`, `EmpiricalWasserstein`, `ContinuousPropagationOfChaos`,
  `EuclideanGibbs`, `GaussianSmoothing`, `HilbertSampling`.
- **PDEs & Viscosity Solutions (Section `24`, `18/18 Checked` on P2):**
  `PDE.Elliptic.{Variational,Semilinear,Galerkin,P1FEM,BoxSobolev,BoxSobolev1D,Bessel}`,
  `PDE.Parabolic.{Evolution,Semilinear,Variational}`,
  `PDE.Hyperbolic.{Evolution,L2Operators,Variational}`,
  `PDE.HamiltonJacobi.HopfLax`, `PDE.Viscosity.{Basic,Comparison,Perron,Stability,Strip}`,
  `PDE.TransportDamping.{Barriers,Comparison,Singular}`.

## 10. Minimal Working Import Pattern

```lean
import OptimizationDynamics.DecisionProcess.General.TimeSeparation
import OptimizationDynamics.VI.ApproxSolutionSeparation
import OptimizationDynamics.Unification.CostRewardBridge
```

Verify any theorem's exact axioms in your own scratch file using:

```lean
#print axioms OptimizationDynamics.GeneralMDP.env_time_vs_alg_time_vi_bound
```
