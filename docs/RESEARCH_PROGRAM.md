# P0/P1/P2 research program and coverage ledger

This roadmap records mathematical coverage, restricted interfaces and remaining generalizations.
The library covers controlled processes, finite-chain invariance and mixing, Poisson
equations, full-history discounted MDP optimality, Markov games, discrete control, and finite
mean-field populations, fixed-point foundations, Berge optimization, KKM and minimax theory,
topological, weakly compact and coercive VI existence, and finite Nash, quantal-response,
and Fink equilibrium existence, Polish-space measurable selection, Castaing representations,
measurable optimization with varying compact constraints, and raw Aumann integration
with constructed integrable selections, attained linear support interchange, and Hilbert
weak compactness and raw closedness under integrable envelopes on arbitrary measures, and
Lyapunov measurable-weight splitting and partitions, measurable finite convex decompositions,
finite-dimensional Richter–Aumann purification, nonconvex raw compactness, and compact convex
indefinite integral ranges, and constructed Clarke generalized gradients with weak-star
compactness, closed graphs, sum/finite-maximum decompositions, parameter semicontinuity,
and nonsmooth mean values, and regular and norm-limiting subgradient and normal geometry
with contingent/Clarke tangent calculus, guarded dual Clarke normals, exact-penalty constrained stationarity,
and bridges to the existing convex objects, compact uniformization of local norm-limiting KL
inequalities, and finite length with constructed critical limits and exponent-dependent objective
and distance rates for descent trajectories, and constructed nonconvex proximal minimizers
and actual infinite proximal-gradient backtracking paths with uniform descent and relative error,
and finite-length critical convergence from compact initial sublevels and local KL, including
constructed two-block proximal alternating paths and their composite residuals, and exact
finite-block cyclic coordinate minima and nonsmooth stationary cluster sets from compact initial
sublevels, including two-block stationarity without slice uniqueness and convex global-minimum
cluster sets and limiting objective values without slice uniqueness, and actual cyclic
descent and gradient relative error from slice curvature and sublevel derivative regularity,
with constructed finite-length KL trajectories, ordinary critical limits, and exponent-dependent
objective and distance rates, and actual independently sampled finite-block gradient paths
with derived expected residual summability, PL geometric gaps, convex inverse-linear
gaps from bounded initial sublevels, and actual uniformly sampled accelerated coordinate
paths with derived Lyapunov estimates and inverse-quadratic expected objective gaps, and
constructed actual finite-length global PL minimizing trajectories and sharp metric
quadratic growth on real Hilbert spaces without convexity. Convex or finite-dimensional
cases construct closest minima; the convex converse needs no completeness. Actual disjoint-epoch accelerated coordinate restarts have derived schedule products and a constructed fixed period for expected objective halving. It does
**not** complete the full P0/P1/P2 program.

**Checked** identifies an implemented interface or reused upstream fact at the exact scope
stated in its evidence. **Partial** identifies a restricted theorem, interface-only support,
or a remaining generalization. **Open** identifies an audited entry whose theorem
has not been established. **Unassessed** means the coverage assessment does not establish support for the
entry; it does not mean that no relevant result exists in the base library or mathlib.

Coverage labels: 24 Checked, 189 Partial, 8 Open, 414 Unassessed. A label counts one roadmap entry, not a theorem.

No empty interface, assumed conclusion, `sorry`, or new mathematical axiom counts as a
completed existence or convergence theorem. Consult the exact Lean statement and its
provenance rather than inferring a general literature theorem from a topic name.

The [P2 scope, dependencies and provenance record](P2_FORMALIZATION.md) audits all 64 entries
in sections 20, 23 and 24 and records the constructed coercive weak-control and finite potential/planning milestones.

## Dependency sequence

1. Current foundation: existing simplex and minimax → finite/measurable controlled kernels →
   Bellman contractions → constructed policy values and optimal stationary policies →
   discounted occupancies and LP optimum → Markov best-response MDPs and mixed Shapley saddles.
   Audited Brouwer/Kakutani, ported Schauder and KKM, and Ky Fan's inequality now give
   compact-convex topological VI and finite Nash existence.
2. Further probability work: consistency between finite and measurable full-history laws,
   partial-observation policies, pathwise ergodicity, martingale and Markovian-sampling bounds.
   Infinite state-action trajectory laws, finite full-history optimality, invariant probabilities,
   Doeblin mixing and Poisson solvability are proved.
3. Next learning work: stochastic policy evaluation and Q-learning, policy mirror-descent bridges,
   and general-sum full-history deviation guarantees. Finite Markov-game equilibrium existence is
   proved for state-dependent actions and player-specific discounts. The finite discounted
   policy-gradient theorem is proved through the Bellman resolvent and occupancies.
4. Continuous-time work: controlled ODE/inclusion existence, dynamic programming and HJB,
   adjoints and Pontryagin; compatible upstream stochastic calculus before controlled SDEs.
5. Infinite-dimensional work: general-state mean-field consistency, transport/PDE formulations,
   approximation, and PDE-constrained optimization. Continuous-coupling finite discounted
   occupancy equilibrium existence and strict-monotonicity population uniqueness are proved.

These dependencies do not remove the other P1/P2 entries below. Before developing one, audit
its existing local and upstream coverage and select a precise full or restricted statement.

## 2. Functional analysis and variational analysis — P0

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 2.01 | Generalized equations and solution mappings. | Partial | [StrongMonotone](../OptimizationDynamics/VI/StrongMonotone.lean): Constructs the globally Lipschitz solution map of `p ∈ F(x) + N_s(x)` for strongly monotone hemicontinuous fields on nonempty closed convex domains in reflexive real normed spaces. [BrowderMinty](../OptimizationDynamics/Operator/BrowderMinty.lean): Coercive monotone surjectivity and actual two-sided inverses in the strongly monotone case. General nonconvex and multivalued generalized equations remain. |
| 2.02 | General set-valued continuity calculus. | Partial | [SetValued](../OptimizationDynamics/ForMathlib/Topology/SetValued.lean): Lower hemicontinuity of continuous parameter-dependent images and upper hemicontinuity/compact values for compact source sets, using mathlib's correspondence definitions. [Selection guide](MEASURABLE_SELECTION.md): Measurable pullbacks, singleton maps, finite unions, event switches, closed hit sets and closed restrictions of compact-valued correspondences, distance probes, and measurable closed-valued graphs. A closed graph and a common local compact bound give upper hemicontinuity via a compact tube on arbitrary topological spaces; this criterion supplies weak-star Clarke-gradient upper hemicontinuity. General hemicontinuous composition and inverse-image calculus remain. |
| 2.03 | Berge maximum theorem integration. | Checked | [Berge](../OptimizationDynamics/ForMathlib/Topology/Order/Berge.lean): Real min/max value continuity, attained nonempty compact upper-hemicontinuous optimizer fibers, and constructed continuous unique-optimizer selections. Both spaces are arbitrary topological spaces and the objective is continuous only on the feasible graph. |
| 2.04 | Measurable selection theorems. | Checked | [Selection guide](MEASURABLE_SELECTION.md): Kuratowski–Ryll-Nardzewski for arbitrary measurable sources and nonempty closed Effros-measurable fibers in Polish Borel targets; no compactness, boundedness, source topology, or measure completion. Castaing representations give countably many everywhere measurable selectors dense in each fiber, and characterize Effros measurability. Caratheodory objectives have measurable existing min/max values, measurable optimizer correspondences, and constructed measurable optimizers under nonempty compact Effros-measurable parameter-dependent constraints in Polish metric targets; no common compact bound or constraint continuity. The fixed compact-set form permits continuity only on that set in an arbitrary metric ambient space. |
| 2.05 | Brouwer, Kakutani and Schauder fixed-point interfaces. | Checked | [Fixed-point guide](FIXED_POINTS.md): Audited pinned Brouwer/Kakutani proofs, arbitrary-dimensional compact-convex Schauder, and Banach relatively compact image form. |
| 2.06 | Ky Fan inequalities. | Checked | [KyFan](../OptimizationDynamics/ForMathlib/Analysis/Convex/KyFan.lean): Lower-semicontinuous/quasiconcave inequality in arbitrary real topological vector spaces, with any real diagonal upper bound; only convexity of strict upper sections at that bound is needed. The [KKM](../OptimizationDynamics/ForMathlib/Analysis/Convex/KKM.lean) foundation includes infinite families with one compact closed fiber and relative-closed compact-domain fibers. |
| 2.07 | General minimax theorem integration. | Checked | [Minimax](../OptimizationDynamics/ForMathlib/Analysis/Convex/Minimax.lean): Pinned mathlib Sion proof integrated for one compact convex domain, complete densely ordered codomains, and extended-real extrema of real costs; two compact domains additionally give attained real saddles. No finite-dimensionality or boundedness of the maximizing domain is imposed. |
| 2.08 | Weak and weak-star compactness calculus. | Partial | Existing [WeakSpace](../OptimizationDynamics/ForMathlib/Analysis/Normed/Module/WeakSpace.lean): Weak closure, boundedness, reflexivity, Hilbert-space instances, and weak compactness of bounded closed convex sets, reusing pinned mathlib Banach–Alaoglu. Existing [EberleinSmulian](../OptimizationDynamics/ForMathlib/Analysis/Normed/Module/EberleinSmulian.lean): Weak compactness implies weak sequential compactness, and bounded reflexive-space sequences have weak subsequences. The general converse remains unformalized. These existing foundations are now reused by weak/coercive VI existence. |
| 2.09 | Fenchel–Rockafellar duality. | Checked | [Fenchel guide](FENCHEL_DUALITY.md): Continuity-form strong duality with an actual attained continuous-dual multiplier on arbitrary real normed spaces. No completeness, lower semicontinuity, finite-dimensionality, or primal minimizer is assumed. The primal and conjugate values retain infinities; unbounded-below primal values are included. The local finite-upper-bound qualification is explicit, with a continuous-at-an-interior-domain-point wrapper. Weaker relative-interior and strong-relative-interior qualifications are not claimed. |
| 2.10 | Maximal monotone sum theorems. | Checked | [MaximalSum](../OptimizationDynamics/Operator/MaximalSum.lean): Rockafellar sums of two arbitrary maximal monotone graphs on real Hilbert spaces, under the closed-subspace cone qualification on their domain difference. Yosida regularization constructs the full identity-plus-sum range. Corollaries cover radial/full-space, interior-domain, arbitrary full-domain multivalued graphs, continuous or hemicontinuous monotone fields without global Lipschitz bounds, and qualified normal-cone perturbations. [Sum guide](MONOTONE_SUMS.md): Exact hypotheses and constructed resolvent regressions, including a proper closed subspace. |
| 2.11 | Rockafellar cyclic monotonicity theorem. | Checked | [Rockafellar guide](ROCKAFELLAR.md): Finite-cycle predicates on the existing graph API, actual normalized chain-supremum potential construction, cyclic containment characterization in arbitrary real inner product spaces, and maximal-cyclic graph characterization in arbitrary real Hilbert spaces. Subdifferential inclusion determines both the effective domain and the potential up to an additive constant; the explicit antiderivative recovers the normalized objective. No global domain closedness, finite-dimensionality, supplied potential, or supplied resolvent is assumed. |
| 2.12 | Clarke generalized gradients. | Partial | [Clarke guide](CLARKE.md): Extended-real neighboring directional derivatives, finite sublinear and directional Lipschitz calculus, Hahn–Banach construction of actual directionally attaining continuous-dual gradients, nonemptiness, norm bounds, convexity, and weak-star compactness on arbitrary real seminormed spaces. Fermat rules, exact scalar and negation rules, strict Fréchet collapse, and Lebourg mean values with constructed open-segment points and dual witnesses. Convex functions continuous at the base point agree with the global dual subgradient inequality and the existing Hilbert `subdifferentialOn` graph. Regular and norm-limiting real-function subgradients are included in the shared Clarke gradient without local Lipschitz continuity. Pointwise continuous-dual stability along arbitrary nontrivial filters, eventual membership, and a weak-star closed graph are proved for every real function in the extended Clarke model. Infinite-dimensional ℓ¹ coordinate evaluations converge weak-star with constant dual norm one; a square-root norm tests the absence of a local Lipschitz assumption. Clarke sum inclusions construct actual dual decompositions, finite sums include the empty case, and finite maxima have actual convex weights supported on active branches. Joint directional upper semicontinuity and weak-star upper hemicontinuity of gradients follow under pointwise local Lipschitz continuity, using compact bounds and the existing weak dual and standard simplex, without finite dimension, completeness, or reflexivity. Strict sum inclusion, inactive weights, and failure of continuity/lower hemicontinuity are tested. Exact scalar-outer chain rules allow all derivative signs on real seminormed spaces. Strict vector-inner chain inclusions construct actual outer dual gradients in arbitrary real normed spaces using weak-star compact image separation. Continuous linear and equivalence transports retain arbitrary real functions and infinite directional values without local Lipschitz assumptions. Infinite-dimensional ℓ¹ witnesses, strict chain inclusion, and outer-Lipschitz necessity are tested. General nonsmooth vector-inner generalized-Jacobian chains and further parameter calculus remain. |
| 2.13 | Fréchet and limiting subdifferentials. | Partial | [Variational geometry](VARIATIONAL_GEOMETRY.md): Extended-real regular subdifferentials with finite-base conventions, closedness and convexity, finite-valued Fermat rules, superadditivity, exact smooth perturbations, and epigraph-normal characterization on arbitrary real normed spaces. Convex epigraphs give the global dual inequality; the existing Hilbert effective-domain subdifferential graph is recovered without continuity, closedness, completeness, or a nonempty domain. Regular real-function subgradients are included in the shared Clarke gradient, with a strict-inclusion cusp witness. Norm-limiting subdifferentials use actual regular witnesses with energy convergence; proved closed values, energy-closed graphs, Fermat rules, binary/finite separable inclusions, exact continuous-linear-equivalence pullbacks, indicator-normal equivalence with explicit feasibility/closedness, C¹ perturbations, and smooth singleton values. Convex epigraphs give limiting–regular equality and recover the existing Hilbert effective-domain graph. Finite-jump and nonconvex indicator regressions test the hypotheses. Exact regular coordinate factorizations at finite coordinate values, limiting factorizations for continuous real summands, finite PiLp transport, Euclidean Riesz-coordinate forms, and smooth-plus-separable stationarity are proved; L¹ dual-box and coupled-smooth regressions check the interfaces. Limiting-to-Clarke inclusion holds for every real function, and the norm at zero has exactly the closed dual unit ball as its limiting subdifferential. General fuzzy sum/chain calculus and weak-star limiting-subdifferential variants remain. |
| 2.14 | Tangent and generalized normal cones. | Partial | [Variational geometry](VARIATIONAL_GEOMETRY.md): Regular normals via relative neighborhoods, norm-limiting normals via actual convergent sequences, closed/conic structure, polarity against pinned mathlib `tangentConeAt`, open and convex normal regularity, and smooth constrained Fermat rules. At feasible convex points both cones equal the existing continuous-dual normal cone. Exact coordinate-axes formulas prove nonregularity and nonconvex limiting normals. Nonclosed-set boundary regressions preserve the distinction between regular feasibility and limiting closure membership. Indicator subdifferentials agree with these cones with feasibility and closedness hypotheses stated explicitly. The existing contingent cone now has positive-step sequences, finite unions and boxes, linear transport, convex radial closures, and qualified subspace intersections. Guarded distance Clarke tangents are closed convex subcones and agree with the contingent cone at feasible convex points; dyadic gaps prove strict inclusion otherwise. Dual Clarke normals are weak-star closed, contain regular normals, and bridge to the existing convex normal. Exact distance penalization constructs nonsmooth constrained stationarity. The Slater-qualified normal-intersection inclusion bounds multipliers to establish weak-star closedness and constructs actual decompositions. A KKT extension constructs objective/constraint gradients and complementary multipliers, requiring strict descent only for active inequalities. The smooth square constraint proves failure without Slater. Weak-star limiting normals and further tangent extensions remain. |
| 2.15 | Metric regularity and subregularity. | Unassessed | — |
| 2.16 | Error bounds and calmness. | Partial | [StrongMonotone](../OptimizationDynamics/VI/StrongMonotone.lean): Global norm bounds from dual and normal-cone residuals, and a constructed solution map with load Lipschitz constant `1/μ`, for the positively strongly monotone subclass. General set-valued calmness and weaker error-bound hypotheses remain. |
| 2.17 | Epi-convergence and Mosco convergence. | Unassessed | — |
| 2.18 | Sensitivity of optimization and equilibrium solutions. | Unassessed | — |
| 2.19 | Measurable correspondences and multifunction integration. | Partial | [Selection guide](MEASURABLE_SELECTION.md): Effros calculus, Castaing characterization, measurable distance probes and graphs, and varying-constraint measurable optimization. [Aumann guide](AUMANN_INTEGRALS.md): Constructed integrable selectors, scalar norm-envelope characterization, raw integral calculus and exact formulas, and attained linear support interchange for compact-valued measurable correspondences in separable Banach spaces. [AumannCompactL1](../OptimizationDynamics/ForMathlib/MeasureTheory/Integral/AumannCompactL1.lean): Weak compactness and norm closedness of the actual integral for arbitrary measures, complete real Hilbert targets, almost-sure closed convex fibers, and an L¹ norm envelope; norm compactness in finite dimensions. The density reduction handles zero-density regions and empty selection sets. No correspondence measurability or target separability is needed for compactness. [Atomless](../OptimizationDynamics/ForMathlib/MeasureTheory/Measure/Atomless.lean) and [AtomlessRegular](../OptimizationDynamics/ForMathlib/MeasureTheory/Measure/AtomlessRegular.lean): Intrinsic atomlessness, Sierpinski exact masses, finite small-mass partitions, finite-sum and absolute-continuity stability, and proved Lebesgue instances. [Lyapunov](../OptimizationDynamics/ForMathlib/MeasureTheory/Integral/Lyapunov.lean): Constructed simultaneous proportional splits of finite measure families and signed finite-dimensional integrands, and convexity of their ranges. [AumannLyapunov](../OptimizationDynamics/ForMathlib/MeasureTheory/Integral/AumannLyapunov.lean): Nonatomic convexity for arbitrary finite-dimensional fibers over finite measures and exact finite constant-fiber convexification on atomless probability spaces. [LyapunovWeighted](../OptimizationDynamics/ForMathlib/MeasureTheory/Integral/LyapunovWeighted.lean): Constructed events replace arbitrary almost-everywhere measurable `[0,1]` weights for L¹ finite-dimensional vector maps and finite families; scalar L² extreme points and exact norm-density reduction handle zero densities. [LyapunovPartition](../OptimizationDynamics/ForMathlib/MeasureTheory/Integral/LyapunovPartition.lean): Constructed everywhere measurable partitions for finite nonempty outcome types, all cross vector integral identities, and actual glued integrals under simplex conditions only almost everywhere. [AumannPurification](../OptimizationDynamics/ForMathlib/MeasureTheory/Integral/AumannPurification.lean): Constructed finite-dimensional Richter–Aumann purification, exact moving-fiber convex-hull invariance, and nonconvex raw compactness and closedness for finite atomless measures, Effros measurability, almost-sure closed fibers, and L¹ envelopes; empty or unbounded exceptional null fibers are allowed. Measurable Berge constructs finite Caratheodory decompositions; no supplied decomposition, partition, or completed source measure. [AumannFiniteDimensional](../OptimizationDynamics/ForMathlib/MeasureTheory/Integral/AumannFiniteDimensional.lean): Convex-fiber compactness over arbitrary measures in any finite-dimensional real normed target via continuous-linear-equivalence transport. [LyapunovCompact](../OptimizationDynamics/ForMathlib/MeasureTheory/Integral/LyapunovCompact.lean): Compact convex range of actual indefinite finite-dimensional Bochner integrals. [Measure-family compactness](../OptimizationDynamics/ForMathlib/MeasureTheory/Measure/LyapunovCompact.lean): Compact convex mass ranges for arbitrary finite families of finite atomless measures via constructed Radon–Nikodym densities under their finite sum, including empty index types. Further infinite-dimensional Banach integration and purification extensions remain. |
| 2.20 | Infinite-dimensional Lagrange multiplier theory. | Partial | [FenchelRockafellar](../OptimizationDynamics/Prox/FenchelRockafellar.lean): Constructs continuous-dual multipliers for qualified convex composite minima on arbitrary real normed spaces. [SubdifferentialCalculus](../OptimizationDynamics/Prox/SubdifferentialCalculus.lean): Converts them to existing Hilbert-space subdifferential and adjoint inclusions. General nonlinear constraints and weaker equality-constraint qualifications remain. |

## 3. Dynamical systems — P0

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 3.01 | General discrete-time dynamical systems. | Partial | [ScheduledIteration](../OptimizationDynamics/Dynamics/FixedPoint/ScheduledIteration.lean): Constructed unique whole trajectories for arbitrary total time-dependent maps, autonomous-iterate compatibility, restart laws and time-dependent set preservation on arbitrary state spaces. [FiniteHorizon](../OptimizationDynamics/OptimalControl/FiniteHorizon.lean): Nonautonomous controlled updates and finite-horizon feedback costs. Further topological dynamics remain. |
| 3.02 | Continuous-time semiflows. | Partial | [ODE flows](ODE_FLOWS.md): Standard mathlib Flow types, actual globally Lipschitz autonomous Banach-space flows and nonnegative-time semiflows, spatial estimates, and forward-invariant restrictions. An actual half-line time-one map is proved non-surjective. Broader local and nonunique semiflow generation remains. |
| 3.03 | Nonautonomous flows and cocycles. | Partial | [ScheduledIteration](../OptimizationDynamics/Dynamics/FixedPoint/ScheduledIteration.lean): Constructed unique discrete paths, restart laws and varying constraints. [ODE flows](ODE_FLOWS.md): Constructed global nonautonomous evolution on real Banach spaces from uniform spatial Lipschitz and sectionwise time-continuity data, exact cocycle and inverse laws, joint continuity in both times and state, actual homeomorphisms, and a standard time-state skew-product flow. General local domains and weaker time/state regularity remain. |
| 3.04 | Local and global flow existence. | Partial | [ODE flows](ODE_FLOWS.md): Audited pinned mathlib local Picard–Lindelöf and C¹ existence/uniqueness, shared standard-curve interval gluing, and a proved uniform-step construction of unique entire curves and actual continuous global flows from continuous-in-time uniformly globally Lipschitz data on real Banach spaces. No field-value bound or supplied solution family is needed. [Actual gradient flows](GRADIENT_FLOWS.md) bridge the existing forward interface with exact uniqueness domain and derive convex objective bounds, strongly monotone stationary targets and state convergence, and PL minima and objective limits from original data. Whole-line Carathéodory evolution also has jointly continuous initial-time, final-time and state dependence and actual evolution homeomorphisms under locally integrable coefficients. General maximal local flows and continuation on open domains remain. |
| 3.05 | Carathéodory solutions. | Partial | [Carathéodory guide](CARATHEODORY.md): Constructed forward and backward AC solutions on arbitrary finite closed intervals in real Banach spaces from measurable time sections, integrable origin values and an integrable global spatial Lipschitz bound. Composition integrability is derived; no path, finite dimension or separability is assumed. Integral/differential equivalence, genuine unique existence on the standard interval continuous-map space, interval-restricted extension uniqueness, scalar L¹ Grönwall, actual-path spatial and general field-perturbation bounds, mutual endpoint inverses, and Hilbert linear adjoint existence/duality are proved. Bounded Carathéodory fields on proper real normed spaces also construct non-Lipschitz Peano solutions from any initial time by native Arzelà–Ascoli and the existing Schauder theorem, including actual selected paths and explicit nonuniqueness regressions. Original L² feedback bounds derive integrable field coefficients, and signed L¹ comparison handles coefficients of either sign. Arbitrary initial times on finite intervals and original whole-line locally integrable field data now construct unique global nonlinear evolution, its integral equation, restart and inverse laws, integrated spatial bounds, joint continuity in all three parameters, and actual evolution homeomorphisms. Tests identify paths across time discontinuities and exact evolution for x' = t*x beyond uniform time Lipschitz bounds. Local spatial domains, local growth bounds and continuation remain. |
| 3.06 | Filippov solutions. | Partial | [Filippov guide](FILIPPOV.md): Original a.e. linear growth and positivity of open sets construct actual global forward solutions in finite-dimensional real normed spaces, with native absolute continuity and the original coefficient's exponential envelope. Essential convexification has closed graphs, native upper hemicontinuity, nonempty compact convex values, null-modification invariance, and singleton continuity values; all regularity is derived. Tests identify actual selected paths, a full interval at an inward jump, sliding on a spatial null set with failure of the original ODE a.e. in time, and emptiness for the zero measure. Raw nonautonomous fields, local maximal continuation, and general infinite-dimensional existence remain. |
| 3.07 | Differential inclusion existence. | Partial | [Constructed inclusions](DIFFERENTIAL_INCLUSIONS.md): Actual finite and global forward trajectories from original native upper-hemicontinuous, nonempty closed convex data with bounded or linearly growing velocities in finite-dimensional real normed spaces. Euler compactness, derivative membership, continuation, and the exponential trapping bound are proved; no solution family or invariant region is assumed. Nonautonomous fields with original closed space-time graphs, nonempty convex fibers and linear state growth uniform on each compact time interval also construct actual global forward paths, with native local absolute continuity and finite-prefix Lipschitz bounds. Tests identify the selected path for x′=t*x and a genuinely multivalued time-dependent sliding fiber. Merely measurable time dependence and general infinite-dimensional existence remain. |
| 3.08 | Marchaud maps. | Partial | [Marchaud](../OptimizationDynamics/ForMathlib/Analysis/ODE/DifferentialInclusion/Marchaud.lean): Classical compact-convex/native-upper-hemicontinuous/global-linear-growth data, a finite-dimensional closed-graph factory, and actual selected global forward solutions with native absolute continuity and a derived exponential envelope. Further closure calculus, parameter stability, and broader existence regimes remain. |
| 3.09 | Projected dynamical systems. | Partial | [Projected flows](PROJECTED_FLOWS.md): Original continuous monotone fields and nonempty closed convex constraints construct actual feasible paths with native absolute continuity and the explicit tangent-cone metric-projection equation a.e. on arbitrary real Hilbert spaces. Constructed integral velocities, normal-cone maximality, implicit-Euler limits, feasible derivatives and normal orthogonality derive the result, with no finite dimension, target separability, global field Lipschitz or velocity growth bound, or supplied path. The actual evolution preserves feasibility, restarts, contracts and fixes VI equilibria. A cubic tests boundary sticking and nonstationary motion; actual `ℓ²` evolution is identified as the exponential path. General nonmonotone fields remain. |
| 3.10 | Nagumo viability theorem. | Partial | [Nagumo guide](NAGUMO.md): Exact native contingent-cone characterization of forward invariance for actual constructed globally Lipschitz flows and arbitrary closed sets in proper real normed spaces, including boundary-only tangency. A native scalar lower-right Dini comparison proves sufficiency; the existing secant-limit API proves necessity on arbitrary real Banach spaces without closedness or properness. Nonconvex nonlinear invariance, backward escape, and failure without closedness are tested. Differential-inclusion viability, local fields and broader infinite-dimensional sufficiency remain. |
| 3.11 | Forward invariance criteria. | Partial | [Invariance and inputs](INVARIANCE_AND_INPUTS.md): Native absolutely continuous scalar barriers and squared-norm calculus derive ball invariance for actual Carathéodory evolution in arbitrary Hilbert spaces from a.e. radial nonpositivity on the strict exterior, with arbitrary centers and no compactness or supplied trap. [Nagumo guide](NAGUMO.md): Original globally Lipschitz field tangency characterizes actual forward invariance of arbitrary closed domains in proper real normed spaces; boundary-only criteria and Banach-space necessity are proved. Nonconvex domains, backward escape, missing closedness and misplaced barriers are tested. More general nonautonomous, nonsmooth and inclusion criteria remain. |
| 3.12 | General LaSalle invariance principle. | Partial | [Invariant](../OptimizationDynamics/Dynamics/Lyapunov/Invariant.lean), audited in this program: For an arbitrary continuous real-time flow and compact forward-invariant domain, a continuous Lyapunov function with nonnegative orbitwise dissipation has its omega-limit set in the largest invariant zero-dissipation subset, and the actual trajectory eventually enters every open neighborhood of that invariant set. Further semiflow and nonsmooth/inclusion forms remain. |
| 3.13 | Lyapunov stability hierarchy. | Partial | [Invariant](../OptimizationDynamics/Dynamics/Lyapunov/Invariant.lean), audited in this program: A strict continuous Lyapunov minimum gives neighborhood stability relative to a compact forward-invariant domain of a general continuous real-time flow. Full stability/attractivity hierarchies and converse constructions remain. |
| 3.14 | Input-to-state stability. | Partial | [Invariance and inputs](INVARIANCE_AND_INPUTS.md): Original locally integrable drift data, a bounded linear input map, and locally integrable inputs construct the actual driven trajectories. A.e. quadratic radial drift dissipation and an a.e. forward input norm bound derive an explicit exponentially decaying transient plus gain ‖B‖ M/μ and eventual entry into every strict enlargement of that gain ball, on arbitrary Hilbert state and real normed input spaces. Scalar tests attain the asymptotic gain and prove unbounded actual response with zero damping. Nonadditive inputs and general nonlinear ISS Lyapunov criteria remain. |
| 3.15 | Spectral-radius stability. | Partial | [Linear stability](LINEAR_STABILITY.md): Native Gelfand convergence gives uniform geometric power bounds at every positive rate above the original spectral radius in arbitrary complex Banach algebras. Spectral radius below one is equivalent to norm decay of powers, contraction of some positive power, and a uniform geometric estimate for every actual continuous-linear-map iterate and initial state. Tests cover arbitrarily large nonnormal transients, strictness at the unit circle and an infinite-dimensional complex Hilbert space. Real complexification and continuous-time spectral criteria remain. |
| 3.16 | Linearization and indirect Lyapunov methods. | Partial | [Linearization](LINEARIZATION.md): Original differentiability at a fixed point and norm contraction of one positive derivative power construct a neighborhood, geometric bounds for every actual nonlinear iterate, attraction and Lyapunov neighborhood stability. The power criterion works over real or other nontrivially normed fields without completeness or finite dimension; complex Banach spectral-radius data derive the block length. Nonnormal polynomial regressions allow arbitrarily large derivative norm and prove attraction cannot be global. Instability criteria, real complexification and continuous-time indirect methods remain. |
| 3.17 | Hartman–Grobman theorem. | Unassessed | — |
| 3.18 | Stable and unstable manifold theory. | Unassessed | — |
| 3.19 | Attractors and basins of attraction. | Unassessed | — |
| 3.20 | Poincaré recurrence. | Checked | [Recurrence guide](RECURRENCE.md): Audited pinned mathlib finite-measure conservativeness, measurable-set almost-everywhere infinite return, positive-measure return at arbitrarily large indices, and simultaneous neighborhood recurrence on second-countable spaces with measurable open sets. The native map theorem requires neither invertibility nor continuity. Standard flow sampled-time identities lift the original finite invariant-measure data at one positive step to unbounded real-time and nonnegative-time recurrence. Nonzero measures construct an actual recurrent point from proved existence. Tests identify the selected point for an actual contracting ODE flow and check exceptional orbits, zero-step failure, infinite-measure failure, and unnormalized finite measures. |
| 3.21 | Singular perturbation theory. | Unassessed | — |
| 3.22 | Two-timescale dynamical systems. | Unassessed | — |
| 3.23 | Hybrid dynamical systems. | Unassessed | — |
| 3.24 | Continuous/discrete approximation theorems. | Unassessed | — |
| 3.25 | Crandall–Liggett semigroup construction. | Partial | [Contraction semigroups](CRANDALL_LIGGETT.md): The actual implicit-Euler construction for maximal-monotone graphs on arbitrary real Hilbert spaces has a nonlinear exponential formula on the closure of the domain, mesh independence, contraction and restart laws. A derived time-uniform Euler error gives uniform convergence on every bounded forward interval, including closure-domain initial states. Joint continuity bundles the actual evolution in native `Flow NNReal`; a constrained example identifies the actual path and proves a time map merges distinct states. The existing integral and arbitrary-Hilbert strong-solution results are reused. General Banach-space accretive generation remains. |

## 4. Probability and stochastic processes — P0

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 4.01 | Unified controlled stochastic process interface. | Partial | [ControlledProcess](../OptimizationDynamics/Probability/ControlledProcess.lean): Measurable state-action Markov kernel; observation and controlled SDE interfaces remain open. |
| 4.02 | Markov chain trajectory measures. | Checked | [StateActionProcess](../OptimizationDynamics/Probability/StateActionProcess.lean): General measurable infinite state-action trajectory probabilities via mathlib Ionescu–Tulcea, with prescribed initial marginals; [FiniteHistory](../OptimizationDynamics/Probability/FiniteHistory.lean): normalized, consistent finite histories. |
| 4.03 | Transition kernel composition. | Checked | [ControlledProcess](../OptimizationDynamics/Probability/ControlledProcess.lean): Reuses mathlib `Kernel.comp`, its associativity, and Markov-kernel instances. |
| 4.04 | Policy-induced transition kernels. | Partial | [StateActionProcess](../OptimizationDynamics/Probability/StateActionProcess.lean), [ControlledProcess](../OptimizationDynamics/Probability/ControlledProcess.lean), and [FiniteHistory](../OptimizationDynamics/Probability/FiniteHistory.lean): Stationary, state-history and full sampled state-action history policies. Measurable state-dependent admissibility remains open. |
| 4.05 | Conditional transition identities. | Partial | [StateActionProcess](../OptimizationDynamics/Probability/StateActionProcess.lean): Constructed conditional next-pair and controlled next-state laws given the full sampled history, on standard Borel spaces. Partial-observation conditioning remains open. |
| 4.06 | Strong Markov property. | Partial | [Strong Markov](STRONG_MARKOV.md): Original Markov kernels and initial probabilities construct actual discrete chain laws on arbitrary nonempty standard Borel spaces. Native deterministic conditional distributions, the tower property and the native stopped sigma-algebra derive every bounded measurable future test expectation at any a.s. finite stopping time, without a deterministic bound on that time. Actual stationary randomized controlled trajectories are connected through their induced kernel. Tests compute random-time one- and two-step probabilities and refute an anticipating stopping rule. Continuous-time theory and broader integrability classes remain. |
| 4.07 | Invariant distributions. | Partial | [FiniteInvariant](../OptimizationDynamics/Probability/FiniteInvariant.lean): Every nonempty finite chain has an invariant probability; Doeblin uniqueness. [Original irreducible finite chains](FINITE_IRREDUCIBLE_POISSON.md) have a constructed unique invariant probability, including periodic chains. [FiniteKernelInvariant](../OptimizationDynamics/Probability/FiniteKernelInvariant.lean): exact equivalence with mathlib kernel invariance. [Feller and Foster–Lyapunov](FOSTER_LYAPUNOV.md): Original weakly continuous kernels on separable metric Borel spaces construct actual invariant probabilities from derived tightness of Cesàro laws; compact state spaces need no drift input. An original continuous inf-compact additive geometric drift gives existence with a finite moment on noncompact spaces. General non-Feller existence and uniqueness remain. |
| 4.08 | Irreducibility and aperiodicity. | Partial | [Native irreducibility and powered mixing](FINITE_PRIMITIVE_MIXING.md): Original finite stochastic rows are native row-stochastic matrices, and every original matrix power is exactly the converted native kernel power. Native graph irreducibility is proved equivalent to native counting-measure kernel irreducibility, including positive return paths. Original irreducibility and positive holding entries construct a native primitive power and a positive common minorization; raw primitive and holding criteria construct unique invariant laws and quantitative mixing. Tests separate a sparse lazy cycle with no one-step common component from a periodic irreducible toggle. General return-time/gcd period calculus, a full aperiodicity characterization and general-state classification remain. |
| 4.09 | Ergodic theorems for Markov chains. | Partial | [Ergodic](../OptimizationDynamics/Convergence/MarkovChain/Ergodic.lean): Expected empirical-average convergence and O(1/N) bias from a Poisson solution. [Actual-path strong law](MARKOV_STRONG_LAW.md): Original finite stochastic rows and positive common minorization construct the invariant law and Poisson bias, then prove almost-sure sampled empirical-average convergence from every native initial probability for every real observable. A shared native martingale-difference strong law derives the limit under weighted second-moment summability, uniform variance or original boundedness. General standard-Borel kernels with bounded Poisson bias are covered; persistent, transient and periodic chain regressions test actual paths. [Original finite irreducibility](FINITE_IRREDUCIBLE_POISSON.md) now constructs the unique invariant law and original centered Poisson bias, then gives actual sampled limits for every finite irreducible chain, including periodic chains, from every initial probability. Native primitivity also suffices without one-step minorization. The periodic three-cycle regression proves original Green-series nonsummability while deriving the actual sampled mean without a supplied bias. General Harris recurrence and unbounded-observable ergodic extensions remain. |
| 4.10 | Total variation mixing bounds. | Partial | [Mixing](../OptimizationDynamics/Convergence/MarkovChain/Mixing.lean): Finite Doeblin geometric mixing and convergence; l1Distance is twice total variation. [Original transition powers](FINITE_PRIMITIVE_MIXING.md) give every-horizon geometric contraction, including incomplete blocks. Native primitivity, or original irreducibility and positive holding entries, constructs the block, common mass, unique original invariant law and rate without supplied mixing certificates. A sparse cycle has no one-step common component but a proved two-step rate. General-state and nonuniform mixing criteria remain. |
| 4.11 | Wasserstein mixing bounds. | Partial | [Coupling and Wasserstein mixing](COUPLING_MIXING.md): Original joint kernel rows give geometric contraction of actual marginal-law iterates in the existing Wasserstein-1 cost, including zero contraction and infinite initial cost. Strict contraction gives weak convergence and finite-distance invariant-law uniqueness. Original measurable contractive random updates on proper metric state spaces construct an invariant probability from one finite noise-displacement moment, with a derived first-moment bound and geometric mixing for every finite-first-moment initial law. [Actual trajectory marginals](SAMPLED_LAWS_AND_GLUING.md) identify sampled coordinates, including stationary controlled coordinates, with the original kernel-law iterates and transfer their geometric and weak mixing estimates. Gaussian autoregressive and zero/unit-rate regressions test actual laws. Noncontractive mixing and construction on nonproper complete spaces remain. |
| 4.12 | Foster–Lyapunov drift criteria. | Partial | [Foster–Lyapunov](FOSTER_LYAPUNOV.md): Original weakly continuous Markov rows, a continuous inf-compact nonnegative function and additive drift with coefficient below one construct an actual native invariant probability with a finite moment. Actual orbit and Cesàro moment bounds derive tightness; native Prokhorov, the telescoping transition defect and Portmanteau construct and control the invariant law. Tests identify selected laws for an affine contraction and an unbounded-support Gaussian kernel, and refute integrable invariance for translation at drift coefficient one. General Harris recurrence and non-Feller drift criteria remain. |
| 4.13 | Coupling methods. | Partial | [Kernel couplings](COUPLING_MIXING.md): Existing IsCoupling is propagated through original joint transitions, including different marginal kernels. Original measurable random maps construct synchronous kernels with proved original row marginals and expected-distance contraction. Taking the existing infimum over all initial couplings yields actual Wasserstein contraction without optimal-plan assumptions. Native bounded-Lipschitz Portmanteau gives weak convergence and zero-cost separation. The existing finite standard-Borel measure gluing theorem remains available separately. [Conditional-product gluing](SAMPLED_LAWS_AND_GLUING.md) also constructs a triple probability by sampling the outside coordinates conditionally independently given the middle, retaining both original adjacent pair laws. General measurable coupling selection, infinite-mass gluing and broader coupling constructions remain. |
| 4.14 | Poisson equations for Markov chains. | Partial | [FinitePoisson](../OptimizationDynamics/Probability/FinitePoisson.lean): Constructed absolutely summable Green series and unique centered solution under finite positive common minorization. [Transition powers and original irreducibility](FINITE_IRREDUCIBLE_POISSON.md) construct an original one-step solution by a finite orbit of the existing powered Green-series bias, with a block-length norm bound. Lazification and exact rescaling construct the unique original centered solution and a uniform bias constant for every finite irreducible chain, including periodic chains. Tests compute a constructed periodic bias and prove the original centered series is not summable. General-state Poisson existence and unbounded extensions remain. |
| 4.15 | Martingale central limit theorems. | Partial | [Martingale Gaussian limits](MARTINGALE_CENTRAL_LIMIT.md): Native future adaptedness, original conditional centering, a uniform a.e. bound and convergence in probability of the actual averaged native predictable variance derive convergence of square-root-normalized original sums to the canonical Gaussian law, including zero variance, on arbitrary filtered probability spaces. Conditional variances may vary with time and path. Derived conditional Taylor errors and actual variance compensation, native tower and complex bilinear pull-out, native subsequence extraction and dominated convergence, and native Levy convergence prove the limit without independence, identical distributions or a supplied characteristic certificate. Original finite irreducibility constructs the unique invariant law and centered Poisson bias for every observable; the actual sampled strong law derives averaged native row-variance convergence, then native Slutsky gives actual Gaussian sampled limits from every initial law, including periodic chains. Regressions compute an unequal-row-variance Gaussian limit with variance 10/27 and a periodic zero-variance limit; all earlier common-variance statements are retained. Triangular-array/Lindeberg forms and unbounded extensions remain. |
| 4.16 | Freedman and Bernstein inequalities. | Partial | [Martingale Bernstein bounds](MARTINGALE_BERNSTEIN.md): Native future adaptedness, original conditional centering, boundedness and time-varying deterministic conditional second-moment bounds derive one- and two-sided finite-horizon Bernstein tails on arbitrary probability spaces. Native exponential remainders, conditional pull-out and the tower property derive the restricted MGF bound; native Chernoff gives conservative explicit constants, including zero-variance and zero-horizon cases. Actual Poisson row variances and finite Doeblin criteria give sampled-chain corollaries. [Time-uniform Freedman bounds](MARTINGALE_FREEDMAN.md) construct a native exponential supermartingale with the actual accumulated conditional second moments and derive one- and two-sided crossing bounds through native optional stopping and Ville. Actual Markov row-variance sums give random-budget empirical bounds. Sharper classical constants and extension from absolute increment bounds to one-sided bounds remain. |
| 4.17 | Self-normalized concentration inequalities. | Partial | [Self-normalized confidence](MARTINGALE_SELF_NORMALIZED.md): Original native bounded martingale differences derive all-time confidence from the actual predictable variance. A proved summable failure allocation calibrates simultaneous dyadic variance levels; a constructed selector covers the observed variance within twice the larger of it and a positive regularization. The confidence radius is selected from actual path data, without a variance-budget or level-selection certificate. Actual Markov row-variance sums give empirical-average bounds, tested on state-dependent variances. Vector/matrix bounds, unbounded sub-Gaussian increments, exact Gaussian mixtures and sharper constants remain. |
| 4.18 | Concentration under Markovian sampling. | Partial | [Actual-path concentration](MARKOV_CONCENTRATION.md): Original finite stochastic rows and positive common minorization construct an invariant law and Poisson bias with derived norm bound, then give explicit two-sided empirical-average exponential tails from every native initial probability. General standard-Borel kernels with bounded measurable Poisson solutions are covered. Original adaptedness, conditional centering and boundedness derive the shared Azuma–Hoeffding engine through existing conditional MGF results. Persistent and transient chains test actual paths, the full-minorization endpoint and sharper explicitly computed biases. [Bernstein bounds](MARTINGALE_BERNSTEIN.md) derive actual conditional innovation variances from the original rows, then give variance-sensitive empirical tails and raw finite Doeblin corollaries. [Time-uniform Freedman bounds](MARTINGALE_FREEDMAN.md) control empirical crossings under a random variance budget computed directly from original kernel rows, with a state-dependent-variance regression. [Self-normalized confidence](MARTINGALE_SELF_NORMALIZED.md) constructs the confidence radius from the actual accumulated original row variances and controls all positive horizons without a supplied variance budget. [Original finite irreducibility](IRREDUCIBLE_MARKOV_CONFIDENCE.md) now constructs the unique invariant law and centered original bias for empirical exponential and Bernstein tails, all-time Freedman bounds and self-normalized confidence. Native original row variances construct the finite Bernstein maximum and actual path-dependent budgets. Raw graph-data regressions compute a nonzero bias with unequal row variances and a periodic bias with zero native variance; no bias or variance certificate is supplied. General Harris-chain concentration, unbounded observables, sharper mixing dependence and one-sided increment extensions remain. |
| 4.19 | Brownian motion integration. | Checked | [Constructed Brownian motion](BROWNIAN_MOTION.md): Attributed, tested ports of upstream Kolmogorov extension and Kolmogorov–Chentsov continuity proofs construct real Brownian motion with everywhere continuous, locally Holder paths of every positive exponent below 1/2. The exact pinned native finite-dimensional Gaussian family and native Brownian predicate are reused. The original Wiener measure on the standard continuous-path space is proved to be a probability, uniquely determined by its Brownian coordinate laws, and its actual coordinates form a native martingale in their natural filtration. Gaussian increment, original conditional transition, full future/history independence and covariance regressions use the constructed original probability without a process or law certificate. No stochastic calculus is built from scratch; the root toolchain and dependencies are unchanged. |
| 4.20 | Itô integral and Itô formula integration. | Unassessed | — |
| 4.21 | SDE existence and uniqueness. | Unassessed | — |
| 4.22 | Stochastic differential inclusions. | Unassessed | — |
| 4.23 | Stochastic Lyapunov stability. | Unassessed | — |
| 4.24 | Fokker–Planck equations. | Unassessed | — |
| 4.25 | Euler–Maruyama convergence. | Unassessed | — |

## 5. Convex optimization — P1

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 5.01 | Linear programming duality integration. | Unassessed | — |
| 5.02 | Conic programming. | Unassessed | — |
| 5.03 | Semidefinite programming. | Unassessed | — |
| 5.04 | Second-order cone programming. | Unassessed | — |
| 5.05 | Interior-point methods. | Unassessed | — |
| 5.06 | Self-concordant barriers. | Unassessed | — |
| 5.07 | Primal and dual central paths. | Unassessed | — |
| 5.08 | Frank–Wolfe methods. | Partial | [Frank–Wolfe guide](FRANK_WOLFE.md): Compactness constructs continuous-linear minima, the actual canonical path, exact segment line search and closed-form short steps on the existing iteration interface. Shared derivative calculus and scalar recurrences derive inverse-linear objective error against every feasible comparator and VI gap certificates at actual iterates in [K,2K], and construct minima and convergent actual objective values under convexity. Arbitrary real normed spaces suffice without completeness or finite dimension. Canonical and line-search rates allow L=0; short-step rates require L>0. The minimizing variants also have monotone convergent objective levels for nonconvex objectives under the documented regularity, including stationary short steps at L=0. Exact oscillations and first-update comparisons, symbolic-horizon factories, and index/zero-smoothness counterexamples are tested. The inexact variant constructs scheduled paths for the shared approximate-minimum interface with decaying error, derives objective and true VI gap rates with factor 1+δ and constructed minimum limits, and constructs compact oracle families from the original data. A genuinely inexact first answer and symbolic-horizon factories are tested. Affine-invariant curvature refinements and further variants remain. |
| 5.09 | Away-step Frank–Wolfe. | Unassessed | — |
| 5.10 | Coordinate descent. | Partial | [Coordinate guide](BLOCK_COORDINATE.md): Globally convex differentiable objectives and convex coordinate constraints construct exact cyclic paths and global-minimum cluster sets from one compact initial feasible sublevel, without slice uniqueness or globally compact constraints. Minimum uniqueness constructs whole-path convergence. Strong slice curvature derives sufficient decrease, and derivative regularity on the initial sublevel derives actual gradient relative error. Intrinsic local KL then constructs finite length, ordinary critical limits, and finite, geometric, or polynomial objective and distance envelopes for the actual path. Coupled nonterminating quadratic and quartic regressions test geometric and polynomial regimes. No finite dimension or ambient completeness is needed. Coordinate-gradient variants and convex iteration-complexity bounds remain. |
| 5.11 | Randomized block-coordinate descent. | Partial | [Randomized coordinate guide](RANDOMIZED_COORDINATE.md): Actual block-gradient paths use existing PiLp coordinates and infinite product laws. Slice derivatives and blockwise regularity derive decrease; finite-history integrability and exact fresh-draw averaging need no measurable-objective or integrability witnesses. Arbitrary fixed PMFs with Lᵢ ≤ C pᵢ give summable expected full-gradient squares, best expected O(1/T) squares, nonnegative PL gaps bounded by (1-μ/C)^n, and convex gaps bounded by 2CR²/n on bounded initial sublevels. Actual uniform accelerated states with θₙ=2/(n+2M) have a derived Lyapunov inequality and explicit O(M²/(n+2M)²) expected objective gaps at iteration n+1 from the initial gap and weighted squared distance, without a sublevel radius bound. No finite-dimensional or complete blocks are needed. Convex block regularity also derives the full-gradient constant M B from Lᵢ ≤ B via finite Jensen and shared interpolation, without completeness. Exact fresh-epoch averaging handles shifted independent nonidentical marginals and has an IID nested-expectation form. Exact uniform/biased two-step, accelerated three-step, sharp-constant and fresh-versus-reused-draw regressions check the scope. Actual monotone accelerated restarts use disjoint fresh epochs and construct minima from the original convex block hypotheses and PL. Complete blocks suffice without finite dimension. Arbitrary deterministic schedules have the product of derived epoch factors; a constructed fixed period halves expected gaps at every completed epoch. A constructed universal ruler schedule uses no PL modulus as an algorithmic input; proved bucket counts give exact work and eventual expected decay at power-of-two epoch prefixes without supplied counts or a successful period. Adaptive sampling and history-dependent restart rules, composite coordinate steps and sharper weighted-radius constants remain. |
| 5.12 | Augmented Lagrangian methods. | Unassessed | — |
| 5.13 | Method of multipliers. | Unassessed | — |
| 5.14 | Full ADMM convergence theory. | Unassessed | — |
| 5.15 | Adaptive proximal methods. | Unassessed | — |
| 5.16 | Backtracking line search. | Checked | [Nonconvex proximal guide](NONCONVEX_PROX.md): Proper lower-semicontinuous real-bounded-below nonsmooth terms on proper real inner product spaces have constructed proximal trial points. A quadratic upper model gives a first accepted geometric-grid Armijo trial and a positive uniform stepsize bound, including zero model constant. Actual globally Lipschitz gradients give uniform sufficient decrease, constructed composite limiting-subgradient relative error at each new iterate, and an actual infinite trajectory from any initial point, even one of infinite energy. No trial selector or trajectory is supplied. The proximal minimizers may be nonunique. A finite initial point, compact initial composite sublevel, and local KL at critical points now construct finite length and a critical limit; proximal comparison and lower semicontinuity derive subsequence energy continuity. Two-block alternating methods are separate entries. |
| 5.17 | Inexact proximal point methods. | Unassessed | — |
| 5.18 | Inexact operator splitting. | Unassessed | — |
| 5.19 | Adaptive primal–dual splitting. | Unassessed | — |
| 5.20 | Composite accelerated optimization. | Unassessed | — |
| 5.21 | Universal gradient methods. | Unassessed | — |
| 5.22 | Cutting-plane methods. | Unassessed | — |
| 5.23 | Robust optimization. | Unassessed | — |
| 5.24 | Distributionally robust optimization. | Unassessed | — |

## 6. Nonconvex and nonsmooth optimization — P1

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 6.01 | General criticality notions. | Partial | [Constructed PL minima](PL_QUADRATIC_GROWTH.md) gives finite-length convergence of the actual globally PL gradient path to a constructed global minimum and sharp metric quadratic growth in real Hilbert spaces without convexity. Closest minima are constructed for convex or finite-dimensional objectives; the convex metric-growth converse requires no completeness. [Variational geometry](VARIATIONAL_GEOMETRY.md) provides regular, norm-limiting, and Clarke Fermat rules and exact convex bridges. [Intrinsic KL](SUBDIFF_KL.md) constructs an actual norm-limiting critical limit from sufficient decrease, relative error, compact attraction, energy convergence, and local KL, on arbitrary real normed spaces. [Proximal backtracking](NONCONVEX_PROX.md) additionally constructs an actual finite-length path and critical limit from a compact initial composite sublevel and local KL at critical points, deriving subsequence energy continuity from lower semicontinuity and minimality. Generalized criticality beyond these shared gradient and normal interfaces remains. |
| 6.02 | Second-order stationarity. | Unassessed | — |
| 6.03 | Constrained nonconvex KKT theory. | Partial | [Clarke constraints](../OptimizationDynamics/ForMathlib/Analysis/Calculus/ClarkeConstraints.lean): Constructed objective/constraint gradients, base-set Clarke normals, and nonnegative complementary multipliers at locally Lipschitz constrained local minima. Finite inequality families, including empty families, use one common tangent descent direction for active branches only, on arbitrary real seminormed spaces and arbitrary base sets. [Local KKT](../OptimizationDynamics/VI/KKT/Local.lean): Strict derivatives and a convex base set yield actual multipliers in the existing differentiable KKT and Lagrangian VI interfaces, allowing nonconvex objectives and constraints without global Slater points, completeness, closedness, or finite dimension. Active/inactive multiplier identities, empty types, and smooth square-constraint failure without Slater test the conditions. Equality systems and further qualifications remain. |
| 6.04 | Constraint qualifications: LICQ, MFCQ, CRCQ. | Partial | [Clarke constraints](../OptimizationDynamics/ForMathlib/Analysis/Calculus/ClarkeConstraints.lean) and [local smooth KKT](../OptimizationDynamics/VI/KKT/Local.lean): The inequality-only common active tangent-descent qualification constructs complementary multipliers for finite families. The smooth form uses actual strict derivatives on a convex base set; the nonsmooth form uses Clarke derivatives on an arbitrary base set. Empty and strictly inactive families require no descent witness. LICQ, CRCQ, equality-constrained MFCQ, and general qualification implications remain. |
| 6.05 | Uniformized KL inequality. | Checked | [Intrinsic KL](SUBDIFF_KL.md): Pointwise local norm-limiting KL on a nonempty compact constant finite level set constructs positive spatial and energy radii and one concave desingularizer on a tube. Both infinity guards are explicit; no finite dimension, completeness, lower semicontinuity, or supplied uniform inequality is assumed. Exact continuous-linear-equivalence invariance, actual norm witnesses, and an infinite positive-gap quadratic descent test the interfaces. Automatic KL for particular tame function classes is outside this uniformization statement; exponent rates are recorded in entry 6.06. |
| 6.06 | KL exponent-dependent convergence rates. | Checked | [KL rates](SUBDIFF_KL.md#exponent-dependent-rates): Power KL with `θ ∈ [0,1)`, sufficient decrease, and standard new-iterate relative error yield finite termination at zero, geometric objective and distance envelopes up to one half, and objective order `n^(-1/(2θ-1))` with distance order `n^(-(1-θ)/(2θ-1))` above one half. Pointwise local power properties on an attracting compact constant finite level set construct the critical limit before its rates, without ambient completeness or finite dimension. Actual norm, quadratic, and quartic subgradients test all regimes; the positive quartic path rejects every geometric envelope. Automatic KL for function classes and algorithm-specific proximal/alternating specializations remain separate entries. |
| 6.07 | Proximal alternating minimization. | Checked | [Proximal alternating guide](PROXIMAL_ALTERNATING.md): Jointly lower-semicontinuous real-bounded-below extended-real objectives on proper normed groups construct both successive full-slice proximal minima and an actual infinite path from a finite pair. Positive constant parameters give uniform sufficient decrease in the ordinary product max norm. For two lower-semicontinuous nonsmooth terms and an actually differentiable real coupling, a uniform cross bound on the first partial constructs a new-pair regular/limiting subgradient with standard relative error. A compact initial sublevel and local KL at critical points construct finite length and a critical limit; proximal comparison derives subsequence energy continuity without nonsmooth continuity or supplied minimizers, path, subgradient, level, or limit. Coupled quadratic and nonconvex disconnected-domain regressions exercise the construction. The stated scope is two blocks and constant positive parameters. |
| 6.08 | Block-coordinate minimization. | Partial | [Coordinate guide](BLOCK_COORDINATE.md): Lower semicontinuity and one compact feasible initial sublevel construct exact heterogeneous cyclic minima and whole paths. Continuous coupling plus separable lower-semicontinuous extended-real terms yields finite cluster minima and shared regular/limiting stationarity under the stated slice uniqueness; two blocks need no uniqueness. Convex differentiable objectives give global-minimum clusters and convergent optimal values without uniqueness. Positive slice curvature and sublevel derivative regularity derive descent and actual gradient error for unconstrained smooth objectives. Local intrinsic KL constructs finite length and ordinary critical limits without critical uniqueness, and power exponents give finite termination or geometric/polynomial objective and distance bounds. Nonterminating quadratic/quartic, tie-cycle, nonsmooth-domain, and flat-coordinate regressions test scope. No finite dimension or ambient completeness is needed. Coordinate-gradient, constrained nonsmooth KL rates, and nonseparable nonsmooth extensions remain. |
| 6.09 | Difference-of-convex programming. | Unassessed | — |
| 6.10 | Majorization–minimization. | Unassessed | — |
| 6.11 | Weakly convex optimization. | Unassessed | — |
| 6.12 | Moreau envelope stationarity. | Unassessed | — |
| 6.13 | Nonsmooth subgradient methods. | Unassessed | — |
| 6.14 | Prox-linear methods. | Unassessed | — |
| 6.15 | Trust-region methods. | Unassessed | — |
| 6.16 | Cubic regularization. | Unassessed | — |
| 6.17 | BFGS and L-BFGS. | Unassessed | — |
| 6.18 | Damped Newton globalization. | Unassessed | — |
| 6.19 | Strict-saddle avoidance. | Unassessed | — |
| 6.20 | Perturbed gradient descent. | Unassessed | — |
| 6.21 | Nonconvex oracle lower bounds. | Unassessed | — |
| 6.22 | Bilevel optimization. | Unassessed | — |
| 6.23 | Implicit differentiation of minimizers. | Unassessed | — |
| 6.24 | Hypergradient convergence. | Unassessed | — |

## 7. Variational inequalities and operator theory — P0/P1

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 7.01 | General compact-convex VI existence. | Checked | [TopologicalExistence](../OptimizationDynamics/VI/TopologicalExistence.lean): Linear-pairing VI on any real topological vector space, including weak topologies, under lower semicontinuity of displacement pairings on a nonempty compact convex domain. [Existence](../OptimizationDynamics/VI/Existence.lean): Every continuous normed-space dual field, without finite-dimensionality, completeness, or monotonicity. A countably infinite product cube regression exercises the non-normed interface. |
| 7.02 | Coercive VI existence in unbounded domains. | Partial | [CoerciveExistence](../OptimizationDynamics/VI/CoerciveExistence.lean): Continuous fields in proper normed spaces without monotonicity; pairwise pseudomonotone hemicontinuous fields in arbitrary reflexive normed spaces, including monotone specializations. Closed convex domains may be unbounded. Both a one-sphere outward-pairing criterion and asymptotic normalized-pairing coercivity construct solutions. Brézis-type weak-sequential pseudomonotone generalizations remain. |
| 7.03 | Infinite-dimensional pseudomonotone operators. | Partial | [WeakExistence](../OptimizationDynamics/VI/WeakExistence.lean): The existing pairwise pseudomonotonicity implication supplies a KKM covering in arbitrary real normed spaces. Weak compactness constructs Minty solutions without field continuity; hemicontinuity gives Stampacchia solutions, with bounded reflexive and coercive unbounded-domain forms. Brézis's weak-sequential operator notion and its full existence theory remain. |
| 7.04 | Quasi-variational inequalities. | Unassessed | — |
| 7.05 | Generalized variational inequalities. | Unassessed | — |
| 7.06 | Stochastic variational inequalities. | Unassessed | — |
| 7.07 | Time-dependent variational inequalities. | Unassessed | — |
| 7.08 | Evolutionary variational inequalities. | Unassessed | — |
| 7.09 | Mixed complementarity problems. | Unassessed | — |
| 7.10 | Linear complementarity problem theory. | Unassessed | — |
| 7.11 | Nonlinear complementarity theory. | Unassessed | — |
| 7.12 | Generalized Nash–QVI equivalence. | Unassessed | — |
| 7.13 | VI sensitivity and perturbation theory. | Partial | [StrongMonotone](../OptimizationDynamics/VI/StrongMonotone.lean): Actual unique solutions for every constant dual load on a fixed closed convex domain in a reflexive real normed space, with reciprocal-modulus global Lipschitz sensitivity. General field perturbations and moving feasible domains remain. |
| 7.14 | VI error bounds. | Partial | [StrongMonotone](../OptimizationDynamics/VI/StrongMonotone.lean): Distance to a loaded VI solution is at most `1/μ` times any feasible trial point's dual or normal-cone residual norm. Weaker monotonicity, polyhedral, and local error-bound theories remain. |
| 7.15 | Bregman resolvents. | Unassessed | — |
| 7.16 | Variable-metric operator splitting. | Unassessed | — |
| 7.17 | Hypomonotone operator theory. | Unassessed | — |
| 7.18 | Nonmonotone extragradient methods. | Unassessed | — |
| 7.19 | Sharp weak-Minty convergence rates. | Unassessed | — |
| 7.20 | Stochastic optimistic gradient methods. | Unassessed | — |
| 7.21 | Anchored extragradient rates. | Unassessed | — |
| 7.22 | Adaptive and parameter-free VI methods. | Unassessed | — |
| 7.23 | VI oracle complexity lower bounds. | Unassessed | — |

## 8. Stochastic optimization and approximation — P0/P1

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 8.01 | General stochastic gradient descent theory. | Unassessed | — |
| 8.02 | Biased stochastic gradient estimators. | Unassessed | — |
| 8.03 | Markovian stochastic approximation. | Unassessed | — |
| 8.04 | Asynchronous stochastic approximation. | Unassessed | — |
| 8.05 | Two-timescale stochastic approximation. | Unassessed | — |
| 8.06 | Iterate boundedness criteria. | Unassessed | — |
| 8.07 | Polyak–Ruppert averaging. | Unassessed | — |
| 8.08 | Asymptotic normality. | Unassessed | — |
| 8.09 | Finite-time high-probability bounds. | Unassessed | — |
| 8.10 | Heavy-tailed stochastic oracles. | Unassessed | — |
| 8.11 | Robust gradient estimation. | Unassessed | — |
| 8.12 | Gradient clipping. | Unassessed | — |
| 8.13 | AdaGrad. | Unassessed | — |
| 8.14 | RMSProp. | Unassessed | — |
| 8.15 | Adam convergence and counterexamples. | Unassessed | — |
| 8.16 | Stochastic momentum. | Unassessed | — |
| 8.17 | SVRG. | Unassessed | — |
| 8.18 | SAGA. | Unassessed | — |
| 8.19 | SARAH. | Unassessed | — |
| 8.20 | SPIDER. | Unassessed | — |
| 8.21 | Zeroth-order optimization. | Unassessed | — |
| 8.22 | Stochastic compositional optimization. | Unassessed | — |

## 9. Complexity and performance estimation — P1

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 9.01 | Arbitrary Gram matrix realization. | Unassessed | — |
| 9.02 | Dimension and rank constraints. | Unassessed | — |
| 9.03 | Performance estimation problem equivalence. | Unassessed | — |
| 9.04 | SDP dual certificates. | Unassessed | — |
| 9.05 | Machine-checked numerical certificates. | Unassessed | — |
| 9.06 | Sharp gradient descent rates. | Unassessed | — |
| 9.07 | Sharp acceleration rates. | Unassessed | — |
| 9.08 | Sharp proximal method rates. | Unassessed | — |
| 9.09 | Extragradient performance estimation. | Unassessed | — |
| 9.10 | Monotone operator interpolation. | Unassessed | — |
| 9.11 | Bregman geometry interpolation. | Unassessed | — |
| 9.12 | Multi-query resisting oracles. | Unassessed | — |
| 9.13 | Unrestricted first-order lower bounds. | Unassessed | — |
| 9.14 | Randomized oracle lower bounds. | Unassessed | — |
| 9.15 | Stochastic oracle complexity. | Unassessed | — |
| 9.16 | Communication complexity. | Unassessed | — |
| 9.17 | Decentralized optimization lower bounds. | Unassessed | — |
| 9.18 | Sample complexity of equilibrium computation. | Unassessed | — |

## 10. Static game theory — P0/P1

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 10.01 | General finite mixed Nash existence. | Checked | [NashExistence](../OptimizationDynamics/Game/NashExistence.lean): Arbitrary finite player/action sets with nonempty actions, via continuous VI existence on product simplices. |
| 10.02 | Debreu–Glicksberg–Fan equilibrium existence. | Unassessed | — |
| 10.03 | General correlated equilibrium existence. | Partial | [EquilibriumExistence](../OptimizationDynamics/Game/EquilibriumExistence.lean): Every finite game has a correlated and coarse correlated distribution, obtained from a constructed Nash profile. Infinite-action and measurable-game forms remain. |
| 10.04 | Unconditional quantal response equilibrium existence. | Checked | [EquilibriumExistence](../OptimizationDynamics/Game/EquilibriumExistence.lean): Every finite game with nonempty actions has a logit QRE at every positive temperature, by Brouwer; no supplied equilibrium or structural loss assumption. |
| 10.05 | Bayesian Nash existence. | Unassessed | — |
| 10.06 | Generalized Nash equilibria. | Unassessed | — |
| 10.07 | Shared-constraint games. | Unassessed | — |
| 10.08 | Variational equilibria. | Unassessed | — |
| 10.09 | Stackelberg games. | Unassessed | — |
| 10.10 | Bilevel game formulations. | Unassessed | — |
| 10.11 | Extensive-form games. | Unassessed | — |
| 10.12 | Behavioral and mixed strategy equivalence. | Unassessed | — |
| 10.13 | Kuhn's theorem. | Unassessed | — |
| 10.14 | Subgame-perfect equilibrium. | Unassessed | — |
| 10.15 | Perfect Bayesian equilibrium. | Unassessed | — |
| 10.16 | Trembling-hand perfection. | Unassessed | — |
| 10.17 | Supermodular games. | Unassessed | — |
| 10.18 | Strategic complements and substitutes. | Unassessed | — |
| 10.19 | Congestion games. | Unassessed | — |
| 10.20 | Wardrop equilibria. | Unassessed | — |
| 10.21 | Price of anarchy. | Unassessed | — |
| 10.22 | Price of stability. | Unassessed | — |
| 10.23 | Game smoothness framework. | Unassessed | — |
| 10.24 | Mechanism design. | Unassessed | — |
| 10.25 | Auction theory. | Unassessed | — |
| 10.26 | Equilibrium sensitivity. | Unassessed | — |

## 11. Learning in games — P1

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 11.01 | General best-response inclusion existence. | Unassessed | — |
| 11.02 | Quantitative fictitious play rates. | Unassessed | — |
| 11.03 | Stochastic fictitious play. | Unassessed | — |
| 11.04 | Smooth fictitious play. | Unassessed | — |
| 11.05 | Regret matching. | Unassessed | — |
| 11.06 | Regret matching+. | Unassessed | — |
| 11.07 | Swap regret algorithms. | Unassessed | — |
| 11.08 | Internal regret minimization. | Unassessed | — |
| 11.09 | Counterfactual regret minimization. | Unassessed | — |
| 11.10 | General FTRL dynamics. | Unassessed | — |
| 11.11 | Optimistic FTRL regret bounds. | Unassessed | — |
| 11.12 | Dual averaging. | Unassessed | — |
| 11.13 | Best-response dynamics convergence. | Unassessed | — |
| 11.14 | Brown–von Neumann–Nash dynamics. | Unassessed | — |
| 11.15 | Smith dynamics. | Unassessed | — |
| 11.16 | Projection dynamics. | Unassessed | — |
| 11.17 | General evolutionary dynamics. | Unassessed | — |
| 11.18 | Evolutionarily stable strategies. | Unassessed | — |
| 11.19 | Replicator–mutator dynamics. | Unassessed | — |
| 11.20 | Stochastic replicator dynamics. | Unassessed | — |
| 11.21 | Harmonic-game recurrence. | Unassessed | — |
| 11.22 | Last-iterate convergence in zero-sum games. | Unassessed | — |
| 11.23 | Last-iterate convergence in potential games. | Unassessed | — |
| 11.24 | Learning under bandit feedback. | Unassessed | — |
| 11.25 | Learning with delayed observations. | Unassessed | — |
| 11.26 | Learning with heterogeneous step sizes. | Unassessed | — |
| 11.27 | Nonconvergence and chaotic learning examples. | Unassessed | — |

## 12. Online learning and bandits — P1

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 12.01 | General online convex optimization. | Unassessed | — |
| 12.02 | Dynamic regret. | Unassessed | — |
| 12.03 | Adaptive regret. | Unassessed | — |
| 12.04 | Strongly adaptive regret. | Unassessed | — |
| 12.05 | Exp-concave online optimization. | Unassessed | — |
| 12.06 | Online Newton step. | Unassessed | — |
| 12.07 | Parameter-free online learning. | Unassessed | — |
| 12.08 | Sleeping experts. | Unassessed | — |
| 12.09 | UCB algorithms. | Unassessed | — |
| 12.10 | Thompson sampling. | Unassessed | — |
| 12.11 | KL-UCB. | Unassessed | — |
| 12.12 | EXP3 high-probability bounds. | Unassessed | — |
| 12.13 | EXP3-IX. | Unassessed | — |
| 12.14 | Contextual bandits. | Unassessed | — |
| 12.15 | Linear bandits. | Unassessed | — |
| 12.16 | Combinatorial bandits. | Unassessed | — |
| 12.17 | Bandit convex optimization. | Unassessed | — |
| 12.18 | Bandit lower bounds. | Unassessed | — |
| 12.19 | Online learning with switching costs. | Unassessed | — |
| 12.20 | Online learning in nonstationary environments. | Unassessed | — |

## 13. Deterministic optimal control — P0

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 13.01 | General controlled dynamical systems. | Partial | [FiniteHorizon](../OptimizationDynamics/OptimalControl/FiniteHorizon.lean): Nonautonomous discrete-time control and measurable controlled transitions. |
| 13.02 | Separate state, action and observation spaces. | Partial | [ControlledProcess](../OptimizationDynamics/Probability/ControlledProcess.lean): Separate state and action types; no observation model yet. |
| 13.03 | Admissible control trajectories. | Partial | [FiniteHorizon](../OptimizationDynamics/OptimalControl/FiniteHorizon.lean): Feedback actions are typed by admissible state-dependent action sets; general control trajectories remain open. |
| 13.04 | State and control constraints. | Partial | [FiniteHorizon](../OptimizationDynamics/OptimalControl/FiniteHorizon.lean): State-dependent action types; no general constrained-state viability theorem. |
| 13.05 | Control-to-state operators. | Unassessed | — |
| 13.06 | Open-loop policies. | Unassessed | — |
| 13.07 | Feedback policies. | Partial | [FiniteHorizon](../OptimizationDynamics/OptimalControl/FiniteHorizon.lean): Finite-horizon state feedback indexed by remaining horizon and environment time. |
| 13.08 | Nonanticipative strategies. | Unassessed | — |
| 13.09 | Finite-horizon cost functionals. | Partial | [FiniteHorizon](../OptimizationDynamics/OptimalControl/FiniteHorizon.lean): Running and terminal costs for nonautonomous discrete-time feedback. |
| 13.10 | Infinite-horizon cost functionals. | Partial | [Occupancy](../OptimizationDynamics/DecisionProcess/Finite/Occupancy.lean): Finite discounted stationary occupation costs; undiscounted and continuous-time costs remain open. |
| 13.11 | Optimal control existence. | Partial | [FiniteHorizon](../OptimizationDynamics/OptimalControl/FiniteHorizon.lean): `exists_optimal_feedback` for finite nonempty action types; no continuous-time existence theorem. |
| 13.12 | Filippov–Cesari existence theorem. | Unassessed | — |
| 13.13 | Relaxed controls. | Unassessed | — |
| 13.14 | Differentiability of solution operators. | Unassessed | — |
| 13.15 | Adjoint equations. | Unassessed | — |
| 13.16 | Pontryagin maximum principle. | Unassessed | — |
| 13.17 | Sufficient optimality conditions. | Unassessed | — |
| 13.18 | Dynamic programming principle. | Partial | [FiniteHorizon](../OptimizationDynamics/OptimalControl/FiniteHorizon.lean): Attained discrete finite-horizon backward-induction optimum. |
| 13.19 | Hamilton–Jacobi–Bellman equations. | Unassessed | — |
| 13.20 | HJB verification theorem. | Unassessed | — |
| 13.21 | HJB viscosity solution characterization. | Unassessed | — |
| 13.22 | Equivalence of Bellman and Pontryagin formulations under appropriate hypotheses. | Unassessed | — |
| 13.23 | Linear quadratic regulator. | Unassessed | — |
| 13.24 | Differential Riccati equations. | Unassessed | — |
| 13.25 | Algebraic Riccati equations. | Unassessed | — |
| 13.26 | Controllability. | Unassessed | — |
| 13.27 | Observability. | Unassessed | — |
| 13.28 | Stabilizability and detectability. | Unassessed | — |
| 13.29 | Model predictive control. | Unassessed | — |
| 13.30 | Reachability and viability. | Unassessed | — |
| 13.31 | Robust control. | Unassessed | — |
| 13.32 | Optimal stopping. | Unassessed | — |
| 13.33 | Bang-bang control. | Unassessed | — |
| 13.34 | Direct and indirect numerical methods. | Unassessed | — |

## 14. Markov decision processes — P0

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 14.01 | Finite-state MDP interface. | Checked | [Basic](../OptimizationDynamics/DecisionProcess/Finite/Basic.lean): `FiniteMDP`, with state-dependent action types and cost-minimization convention. |
| 14.02 | General measurable-state MDP interface. | Partial | [ControlledProcess](../OptimizationDynamics/Probability/ControlledProcess.lean): Measurable controlled transition structure only; measurable costs and optimality are not developed. |
| 14.03 | State-dependent action sets. | Partial | [FiniteControlledProcess](../OptimizationDynamics/Probability/FiniteControlledProcess.lean): Finite MDP admissible actions are dependent types `A s`. |
| 14.04 | Transition and reward kernels. | Partial | [Basic](../OptimizationDynamics/DecisionProcess/Finite/Basic.lean): Probability transition rows and scalar expected costs; no reward-distribution kernel. |
| 14.05 | Randomized policies. | Partial | [FiniteControlledProcess](../OptimizationDynamics/Probability/FiniteControlledProcess.lean) and [FiniteHistory](../OptimizationDynamics/Probability/FiniteHistory.lean): Stationary and full-history randomized finite policies; measurable state-history kernels. |
| 14.06 | History-dependent policies. | Partial | [FiniteHistory](../OptimizationDynamics/Probability/FiniteHistory.lean) and [StateActionProcess](../OptimizationDynamics/Probability/StateActionProcess.lean): Finite and measurable full sampled state-action history policies with constructed probability laws. Partial observations remain open. |
| 14.07 | Stationary Markov policies. | Partial | [FiniteControlledProcess](../OptimizationDynamics/Probability/FiniteControlledProcess.lean): Randomized policies and deterministic-policy embedding. |
| 14.08 | Policy-induced trajectory measures. | Partial | [StateActionProcess](../OptimizationDynamics/Probability/StateActionProcess.lean): Measurable full state-action trajectories by mathlib Ionescu–Tulcea, with initial and conditional laws. Equality with finite recursive laws remains open. |
| 14.09 | Discounted return. | Partial | [HistoryOptimality](../OptimizationDynamics/DecisionProcess/Finite/HistoryOptimality.lean): Summable expected discounted return from full-history marginal laws, equal to a stationary policy value. General measurable costs remain open. |
| 14.10 | Finite-horizon return. | Partial | [FiniteHorizon](../OptimizationDynamics/OptimalControl/FiniteHorizon.lean): Discrete deterministic running plus terminal cost. |
| 14.11 | Average reward. | Unassessed | — |
| 14.12 | Value functions. | Partial | [Basic](../OptimizationDynamics/DecisionProcess/Finite/Basic.lean): Constructed discounted finite stationary-policy and Bellman values. |
| 14.13 | Action-value functions. | Partial | [ActionValue](../OptimizationDynamics/DecisionProcess/Finite/ActionValue.lean): Q-Bellman contraction, constructed unique optimal Q-function, equality to actionValue optimalValue, and optimal greedy policy recovery. General measurable models remain open. |
| 14.14 | Advantage functions. | Partial | [Occupancy](../OptimizationDynamics/DecisionProcess/Finite/Occupancy.lean): Action-value minus state-value in `advantage_identity` and `performance_difference`. |
| 14.15 | Bellman expectation operator. | Partial | [Basic](../OptimizationDynamics/DecisionProcess/Finite/Basic.lean): Finite randomized stationary `policyOperator`. |
| 14.16 | Bellman optimality operator. | Partial | [Basic](../OptimizationDynamics/DecisionProcess/Finite/Basic.lean): Finite admissible-action minimum; minima proved attained. |
| 14.17 | Bellman contraction theorem. | Partial | [Basic](../OptimizationDynamics/DecisionProcess/Finite/Basic.lean): `bellmanOperator_contracting` for finite discounted MDPs in the supremum norm. |
| 14.18 | Bellman fixed-point uniqueness. | Partial | [Basic](../OptimizationDynamics/DecisionProcess/Finite/Basic.lean) and [ActionValue](../OptimizationDynamics/DecisionProcess/Finite/ActionValue.lean): Constructed unique policy, optimal state-value, and optimal action-value fixed points for finite discounted models. |
| 14.19 | Optimal stationary policy existence. | Partial | [HistoryOptimality](../OptimizationDynamics/DecisionProcess/Finite/HistoryOptimality.lean): One deterministic stationary policy attains the finite discounted optimum against every randomized full-history policy, for all initial laws. Average-cost and general measurable versions remain open. |
| 14.20 | Sufficiency of Markov policies. | Partial | [HistoryOptimality](../OptimizationDynamics/DecisionProcess/Finite/HistoryOptimality.lean): Every finite discounted full-history policy has a stationary randomized policy with identical occupancy and cost for each initial law. General measurable and undiscounted cases remain open. |
| 14.21 | Value iteration convergence. | Partial | [ValueIteration](../OptimizationDynamics/Convergence/DecisionProcess/ValueIteration.lean) and [QIteration](../OptimizationDynamics/Convergence/DecisionProcess/QIteration.lean): Geometric finite discounted state-value and exact Q-value convergence, with residual certificates. |
| 14.22 | Policy iteration convergence. | Partial | [PolicyIteration](../OptimizationDynamics/Convergence/DecisionProcess/PolicyIteration.lean): Exact-evaluation policy values converge geometrically and attain the optimum after finitely many improvements, even from a randomized initial policy. No explicit iteration bound or optimal-policy uniqueness is asserted. |
| 14.23 | Modified policy iteration. | Unassessed | — |
| 14.24 | Performance difference lemma. | Partial | [Occupancy](../OptimizationDynamics/DecisionProcess/Finite/Occupancy.lean): Stationary randomized finite policies with unnormalized discounted occupancies. |
| 14.25 | Discounted occupancy measures. | Partial | [MarginalFlow](../OptimizationDynamics/DecisionProcess/Finite/MarginalFlow.lean): Summable discounted state-action occupations for arbitrary admissible marginal flows, including constructed full-history laws. |
| 14.26 | Occupancy measure flow constraints. | Partial | [OccupancyPolicy](../OptimizationDynamics/DecisionProcess/Finite/OccupancyPolicy.lean): Finite discounted flow feasibility is equivalent to stationary randomized realization; [MarginalFlow](../OptimizationDynamics/DecisionProcess/Finite/MarginalFlow.lean) derives it from local time-dependent balances. |
| 14.27 | Linear programming formulation of MDPs. | Partial | [Occupancy](../OptimizationDynamics/DecisionProcess/Finite/Occupancy.lean): `occupancy_linear_program` constructs an attained finite discounted LP optimum. |
| 14.28 | Occupancy measure duality. | Partial | [OccupancyPolicy](../OptimizationDynamics/DecisionProcess/Finite/OccupancyPolicy.lean): Every feasible occupancy is reconstructed, weak duality holds, and both primal occupancy and dual Bellman programs attain the same value. General measurable models remain open. |
| 14.29 | Approximate dynamic programming. | Partial | [ActionValue](../OptimizationDynamics/DecisionProcess/Finite/ActionValue.lean): A policy greedy for an approximate Q-function loses at most 2 times the supremum Q-error divided by 1-discount. Function approximation and approximate policy evaluation remain open. |
| 14.30 | Bellman residual error bounds. | Partial | [Optimality](../OptimizationDynamics/DecisionProcess/Finite/Optimality.lean) and [QIteration](../OptimizationDynamics/Convergence/DecisionProcess/QIteration.lean): Supremum-norm state-value and exact Q-iteration error bounds from Bellman residuals divided by 1-discount. |
| 14.31 | Entropy-regularized MDPs. | Unassessed | — |
| 14.32 | Constrained MDPs. | Unassessed | — |
| 14.33 | Robust MDPs. | Unassessed | — |
| 14.34 | Risk-sensitive MDPs. | Unassessed | — |
| 14.35 | Partially observable MDPs. | Unassessed | — |
| 14.36 | Belief-state dynamics. | Unassessed | — |
| 14.37 | Average-reward optimality equations. | Unassessed | — |

## 15. Reinforcement learning theory — P0

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 15.01 | On-policy and off-policy sampling. | Unassessed | — |
| 15.02 | Exploration assumptions. | Unassessed | — |
| 15.03 | Importance sampling for trajectories. | Unassessed | — |
| 15.04 | Monte Carlo policy evaluation. | Unassessed | — |
| 15.05 | Temporal-difference learning. | Unassessed | — |
| 15.06 | TD(λ) and eligibility traces. | Unassessed | — |
| 15.07 | Projected Bellman equations. | Unassessed | — |
| 15.08 | Linear function approximation. | Unassessed | — |
| 15.09 | Q-learning convergence. | Unassessed | — |
| 15.10 | SARSA convergence. | Unassessed | — |
| 15.11 | Markovian-noise Q-learning. | Unassessed | — |
| 15.12 | Finite-time Q-learning bounds. | Unassessed | — |
| 15.13 | Policy gradient theorem. | Partial | [PolicyGradient](../OptimizationDynamics/DecisionProcess/Finite/PolicyGradient.lean): Finite discounted smooth-policy return differentiability, constructed resolvent inverse, occupancy-weighted Q-gradient, and baseline invariance for zero-row-sum directions. General measurable and average-cost versions remain open. |
| 15.14 | REINFORCE. | Unassessed | — |
| 15.15 | Natural policy gradient. | Unassessed | — |
| 15.16 | Fisher information on policy spaces. | Unassessed | — |
| 15.17 | Policy mirror descent. | Unassessed | — |
| 15.18 | Policy gradient domination. | Partial | [PolicyGradientDomination](../OptimizationDynamics/DecisionProcess/Finite/PolicyGradientDomination.lean): Greedy direction attains the policy-gradient gap; positive discounted state coverage bounds global value error by gap divided by (1-discount) times the coverage lower bound. General parameterizations and function approximation remain open. |
| 15.19 | Global policy optimization guarantees. | Partial | [PolicyGradientDomination](../OptimizationDynamics/DecisionProcess/Finite/PolicyGradientDomination.lean): First-order stationary tabular policies are globally optimal under positive discounted state-occupancy coverage. Convergence of policy-gradient algorithms and finite-time optimization rates remain open. |
| 15.20 | Actor–critic convergence. | Unassessed | — |
| 15.21 | Two-timescale actor–critic. | Unassessed | — |
| 15.22 | Entropy-regularized policy optimization. | Unassessed | — |
| 15.23 | Trust-region policy optimization. | Unassessed | — |
| 15.24 | Offline reinforcement learning. | Unassessed | — |
| 15.25 | Concentrability coefficients. | Unassessed | — |
| 15.26 | Optimism-based exploration. | Unassessed | — |
| 15.27 | PAC-MDP guarantees. | Unassessed | — |
| 15.28 | RL regret bounds. | Unassessed | — |
| 15.29 | RL sample complexity lower bounds. | Unassessed | — |

## 16. Stochastic optimal control — P0

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 16.01 | Controlled stochastic processes. | Unassessed | — |
| 16.02 | Adapted admissible controls. | Unassessed | — |
| 16.03 | Progressive measurability. | Unassessed | — |
| 16.04 | Controlled SDEs. | Unassessed | — |
| 16.05 | Strong and weak control formulations. | Unassessed | — |
| 16.06 | Stochastic control existence. | Unassessed | — |
| 16.07 | Relaxed stochastic controls. | Unassessed | — |
| 16.08 | Markovian feedback controls. | Unassessed | — |
| 16.09 | Stochastic dynamic programming. | Unassessed | — |
| 16.10 | Controlled infinitesimal generators. | Unassessed | — |
| 16.11 | Stochastic HJB equations. | Unassessed | — |
| 16.12 | Second-order viscosity solutions. | Unassessed | — |
| 16.13 | Stochastic verification theorem. | Unassessed | — |
| 16.14 | Stochastic maximum principle. | Unassessed | — |
| 16.15 | Backward stochastic differential equations. | Unassessed | — |
| 16.16 | Forward–backward SDEs. | Unassessed | — |
| 16.17 | Stochastic adjoint equations. | Unassessed | — |
| 16.18 | Stochastic linear quadratic control. | Unassessed | — |
| 16.19 | Stochastic Riccati equations. | Unassessed | — |
| 16.20 | Linear quadratic Gaussian control. | Unassessed | — |
| 16.21 | Kalman filtering. | Unassessed | — |
| 16.22 | Separation principle. | Unassessed | — |
| 16.23 | Risk-sensitive stochastic control. | Unassessed | — |
| 16.24 | Stochastic reachability. | Unassessed | — |
| 16.25 | Ergodic stochastic control. | Unassessed | — |
| 16.26 | Distributionally robust stochastic control. | Unassessed | — |
| 16.27 | Stochastic model predictive control. | Unassessed | — |
| 16.28 | Partial-observation stochastic control. | Unassessed | — |

## 17. Markov games and stochastic games — P0

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 17.01 | General stochastic game structure. | Partial | [Basic](../OptimizationDynamics/Game/Stochastic/Basic.lean): Finite discounted general-sum games only. |
| 17.02 | Joint action spaces. | Partial | [Basic](../OptimizationDynamics/Game/Stochastic/Basic.lean): Dependent player action types, finite product joint action space. |
| 17.03 | Agent-specific reward functions. | Partial | [Basic](../OptimizationDynamics/Game/Stochastic/Basic.lean): Player-specific expected costs, minimized rather than rewards maximized. |
| 17.04 | Joint policy profiles. | Partial | [Basic](../OptimizationDynamics/Game/Stochastic/Basic.lean): Stationary general-sum profiles; [History](../OptimizationDynamics/Game/Stochastic/History.lean): two-player zero-sum full-history behavioral profiles and actual joint history laws. |
| 17.05 | Independent randomized policies. | Partial | [History](../OptimizationDynamics/Game/Stochastic/History.lean): Independent action randomization conditional on the entire sampled history; existing product mixed strategies reused. General-sum history-profile interfaces remain open. |
| 17.06 | Correlated joint policies. | Partial | [Basic](../OptimizationDynamics/Game/Stochastic/Basic.lean): Player evaluation through the joint-action MDP; dynamic correlation equilibria remain open. |
| 17.07 | Policy-induced state transitions. | Partial | [Basic](../OptimizationDynamics/Game/Stochastic/Basic.lean): FiniteControlledProcess mixes joint actions into state-transition rows. |
| 17.08 | Individual value functions. | Partial | [Basic](../OptimizationDynamics/Game/Stochastic/Basic.lean): Constructed discounted stationary profile values. |
| 17.09 | Individual action-value functions. | Unassessed | — |
| 17.10 | Markov best-response operators. | Partial | [Basic](../OptimizationDynamics/Game/Stochastic/Basic.lean): Opponents frozen into an induced finite MDP. |
| 17.11 | Best response as an induced MDP. | Partial | [Basic](../OptimizationDynamics/Game/Stochastic/Basic.lean): `policyOperator_bestResponseMDP` and `playerValue_deviate` prove exact evaluation agreement. |
| 17.12 | Policy-space Nash equilibria. | Partial | [Basic](../OptimizationDynamics/Game/Stochastic/Basic.lean): `policyGame` and statewise stationary perfection imply Nash for each probability initial law. |
| 17.13 | Markov perfect equilibria. | Partial | [StateDependent](../OptimizationDynamics/Game/Stochastic/StateDependent.lean) and [StateDependentExistence](../OptimizationDynamics/Game/Stochastic/StateDependentExistence.lean): Statewise stationary perfection, induced best-response MDPs, and existence with finite state-dependent actions and player-specific discounts. General-sum full-history and measurable-space extensions remain. |
| 17.14 | Approximate Markov equilibria. | Partial | [Approximate](../OptimizationDynamics/Game/Stochastic/Approximate.lean): Finite discounted zero-sum full-history saddle-gap and unilateral-improvement certificates from a Shapley residual; [Basic](../OptimizationDynamics/Game/Stochastic/Basic.lean): general-sum approximate stationary perfection interface. |
| 17.15 | Markov perfect equilibrium existence. | Partial | [StateDependentExistence](../OptimizationDynamics/Game/Stochastic/StateDependentExistence.lean): Finite discounted general-sum stationary equilibrium constructed by Kakutani. [History](../OptimizationDynamics/Game/Stochastic/History.lean) additionally proves all full-history deviation guarantees in the zero-sum case. General-sum history guarantees and general spaces remain. |
| 17.16 | Fink's stationary equilibrium theorem. | Checked | [StateDependentExistence](../OptimizationDynamics/Game/Stochastic/StateDependentExistence.lean): Fink stationary equilibrium for arbitrary finite state/player sets, nonempty finite state-dependent actions, arbitrary real costs, and individual discounts below one. The [common-discount interface](../OptimizationDynamics/Game/Stochastic/Existence.lean) embeds exactly. |
| 17.17 | Shapley operator. | Partial | [ZeroSum](../OptimizationDynamics/Game/Stochastic/ZeroSum.lean): Mixed minimax at each state, using the existing finite matrix saddle theorem. |
| 17.18 | Shapley contraction theorem. | Partial | [ZeroSum](../OptimizationDynamics/Game/Stochastic/ZeroSum.lean): Finite discounted supremum-norm contraction, with a constructed fixed point. |
| 17.19 | Zero-sum stochastic game value existence. | Partial | [History](../OptimizationDynamics/Game/Stochastic/History.lean): Constructed finite discounted Shapley value and stationary strategies with opposite guarantees against every full-history behavioral opponent for every initial distribution. General measurable and undiscounted cases remain open. |
| 17.20 | Zero-sum stochastic game value iteration. | Partial | [ShapleyPolicies](../OptimizationDynamics/Convergence/Game/ShapleyPolicies.lean): Geometric continuation error, full-history saddle-gap bounds for extracted strategies, and convergence of their actual payoffs. General measurable and undiscounted cases remain open. |
| 17.21 | General-sum coupled Bellman equations. | Partial | [StateDependentExistence](../OptimizationDynamics/Game/Stochastic/StateDependentExistence.lean): A constructed common policy profile solves every induced best-response Bellman equation, with state-dependent actions and individual discounts. General measurable formulations remain. |
| 17.22 | Stochastic game minimax theory. | Partial | [History](../OptimizationDynamics/Game/Stochastic/History.lean): An attained stationary saddle against all full-history behavioral opponents, using conditional matrix saddles and discounted Bellman verification. General measurable and undiscounted models remain open. |
| 17.23 | Dynamic correlated equilibria. | Unassessed | — |
| 17.24 | Markov coarse correlated equilibria. | Unassessed | — |
| 17.25 | Dynamic exploitability. | Partial | [Approximate](../OptimizationDynamics/Game/Stochastic/Approximate.lean) and [ShapleyPolicies](../OptimizationDynamics/Convergence/Game/ShapleyPolicies.lean): Uniform bounds against every full-history behavioral opponent for finite discounted zero-sum games. General exploitability functionals remain open. |
| 17.26 | Nash gap in policy space. | Unassessed | — |
| 17.27 | Markov potential games. | Unassessed | — |
| 17.28 | Ordinal Markov potential games. | Unassessed | — |
| 17.29 | Monotonicity of policy-space game operators. | Unassessed | — |
| 17.30 | Variational characterizations of Markov equilibria. | Unassessed | — |
| 17.31 | Occupancy measure formulations. | Unassessed | — |
| 17.32 | Entropy-regularized stochastic games. | Unassessed | — |
| 17.33 | Average-reward stochastic games. | Unassessed | — |
| 17.34 | Partially observable stochastic games. | Unassessed | — |
| 17.35 | Cooperative multi-agent decision processes. | Unassessed | — |
| 17.36 | Decentralized POMDPs. | Unassessed | — |
| 17.37 | Stochastic game approximation. | Unassessed | — |
| 17.38 | Equilibrium perturbation and sensitivity. | Unassessed | — |

## 18. Multi-agent reinforcement learning — P0/P1

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 18.01 | Independent Q-learning. | Unassessed | — |
| 18.02 | Minimax Q-learning. | Unassessed | — |
| 18.03 | Nash Q-learning. | Unassessed | — |
| 18.04 | Correlated Q-learning. | Unassessed | — |
| 18.05 | Multi-agent policy gradient. | Partial | [PolicyGradient](../OptimizationDynamics/Game/Stochastic/PolicyGradient.lean): Finite discounted individual return derivatives and policy-gradient formulas with exact joint-state occupancies and opponents held fixed. Under positive state coverage, playerwise first-order stationarity is equivalent to stationary Markov perfection. Learning convergence and general spaces remain open. |
| 18.06 | Multi-agent natural policy gradient. | Unassessed | — |
| 18.07 | Multi-agent actor–critic. | Unassessed | — |
| 18.08 | Policy-space mirror descent. | Unassessed | — |
| 18.09 | Optimistic policy optimization. | Unassessed | — |
| 18.10 | Extragradient policy optimization. | Unassessed | — |
| 18.11 | Regularized best-response learning. | Unassessed | — |
| 18.12 | Multi-agent policy performance difference lemmas. | Unassessed | — |
| 18.13 | Gradient domination in Markov potential games. | Unassessed | — |
| 18.14 | Last-iterate convergence in zero-sum Markov games. | Unassessed | — |
| 18.15 | No-regret learning in stochastic games. | Unassessed | — |
| 18.16 | Learning Markov coarse correlated equilibria. | Unassessed | — |
| 18.17 | Decentralized multi-agent learning. | Unassessed | — |
| 18.18 | Centralized training, decentralized execution. | Unassessed | — |
| 18.19 | Multi-agent exploration. | Unassessed | — |
| 18.20 | Nonstationary opponent models. | Unassessed | — |
| 18.21 | Two-timescale opponent learning. | Unassessed | — |
| 18.22 | Multi-agent sample complexity. | Unassessed | — |
| 18.23 | Multi-agent learning counterexamples. | Unassessed | — |
| 18.24 | Equilibrium selection under regularization. | Unassessed | — |
| 18.25 | Continuous-time limits of policy learning. | Unassessed | — |

## 19. Differential games — P1

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 19.01 | Multi-agent controlled ODEs. | Unassessed | — |
| 19.02 | Agent-specific cost functionals. | Unassessed | — |
| 19.03 | Open-loop Nash equilibria. | Unassessed | — |
| 19.04 | Feedback Nash equilibria. | Unassessed | — |
| 19.05 | Nonanticipative strategies. | Unassessed | — |
| 19.06 | Elliott–Kalton strategies. | Unassessed | — |
| 19.07 | Upper and lower game values. | Unassessed | — |
| 19.08 | Isaacs condition. | Unassessed | — |
| 19.09 | Hamilton–Jacobi–Isaacs equations. | Unassessed | — |
| 19.10 | Differential game verification theorems. | Unassessed | — |
| 19.11 | Coupled Hamilton–Jacobi systems. | Unassessed | — |
| 19.12 | Differential game maximum principles. | Unassessed | — |
| 19.13 | Linear quadratic differential games. | Unassessed | — |
| 19.14 | Coupled Riccati equations. | Unassessed | — |
| 19.15 | Stochastic differential games. | Unassessed | — |
| 19.16 | Stochastic Isaacs equations. | Unassessed | — |
| 19.17 | Cooperative differential games. | Unassessed | — |
| 19.18 | Pursuit–evasion models. | Unassessed | — |
| 19.19 | Differential game approximation. | Unassessed | — |
| 19.20 | Learning dynamics in differential games. | Unassessed | — |

## 20. Mean-field games and mean-field control — P2

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 20.01 | Probability-measure-valued states. | Partial | [Actual discrete law evolution](MCKEAN_VLASOV.md) evolves native P1 probabilities on complete second-countable Borel metric states, derives finite next moments and constructs self-consistent infinite paths with mass one. [FiniteOccupancy](../OptimizationDynamics/Game/MeanField/FiniteOccupancy.lean) separately retains unnormalized discounted occupation-vector states with mass `1/(1-discount)`. General continuous-time probability evolution and broader moment classes remain. |
| 20.02 | McKean–Vlasov dynamics. | Partial | [Constructed discrete McKean–Vlasov laws](MCKEAN_VLASOV.md): Original measurable point updates depend on the current state and its current P1 law. Original mixed global Lipschitz bounds and one reference-law/reference-state noise moment derive finite output moments and the nonlinear law update. Native Ionescu–Tulcea constructs actual infinite paths with the original full-history next-state kernels and exactly self-consistent nonlinear marginals. Strict combined sensitivity constructs a unique stationary P1 law, a geometric original W1 estimate and native weak convergence of actual sampled laws, using proved W1 completeness. Noncompact Gaussian and mean-feedback regressions compute actual transitions and marginals and refute uniqueness at sensitivity one. [Gaussian empirical-mean particles](GAUSSIAN_PARTICLE_CHAOS.md) separately give an original interacting approximation and quantitative chaos from the stationary Gaussian initial population. Continuous-time SDE/PDE dynamics, weaker regularity, controlled equilibria, general interacting approximations and common noise remain. |
| 20.03 | Mean-field interactions. | Partial | [FiniteOccupancy](../OptimizationDynamics/Game/MeanField/FiniteOccupancy.lean) implements additive population-dependent state costs. [Law-dependent finite MFGs](LAW_DEPENDENT_MFG.md) additionally construct an actual discounted equilibrium with continuous population- and action-dependent costs and transition probabilities, using the normalized discounted occupation law. [Discrete McKean–Vlasov updates](MCKEAN_VLASOV.md) separately construct genuine law-dependent transitions and self-consistent paths on complete second-countable Borel metric spaces from original sensitivity and noise data. General nonlinear continuous-time interactions, weaker regularity and broader controlled-game equilibrium couplings remain. |
| 20.04 | Propagation of chaos. | Partial | [Actual Gaussian mean-feedback particles](GAUSSIAN_PARTICLE_CHAOS.md) construct the original empirical-mean interacting kernel and native infinite trajectory from a stationary Gaussian product initial law. Native kernel intertwining derives every actual common-shift mixture marginal, coordinate law and distinct-particle covariance. The intended Gaussian solves the original nonlinear population update. For strict feedback, an actual coupling gives uniform-in-time original W1 error at most `sqrt(b²s²/(N(1−b²)))` in the product maximum metric. Every fixed-coordinate native law converges in W1 and weakly to the product population along every time schedule. Actual positive finite-particle covariance and critical-feedback variance two test dependence and stability. General state feedback, nonlinear or controlled interactions, broader initial populations, continuous time and path-space chaos remain. |
| 20.05 | Representative-agent control problems. | Partial | [FiniteOccupancy](../OptimizationDynamics/Game/MeanField/FiniteOccupancy.lean) constructs an optimal frozen-population occupancy response. [Law-dependent finite MFGs](LAW_DEPENDENT_MFG.md) extend representative-agent existence to original continuous population-dependent costs and stochastic transition rows with a common strict discount, deriving actual value continuity and a realizing policy optimal against every frozen-population full-history deviation. [First-order real control](FIRST_ORDER_MEAN_FIELD_GAMES.md) adds original all-L² time controls, constructed and unique absolutely continuous states, actual cost attainment and comparisons against every original admissible state. General measurable, nonlinear or stochastic continuous-time control remains. |
| 20.06 | Mean-field consistency conditions. | Partial | [FiniteExistence](../OptimizationDynamics/Game/MeanField/FiniteExistence.lean) constructs consistency for continuous additive coupling with population-independent transitions and unnormalized discounted mass. [Law-dependent finite MFGs](LAW_DEPENDENT_MFG.md) construct a probability population and actual policy consistent with their own population-dependent transitions via normalized discounted occupancy. Explicit examples distinguish that aggregate law from actual time marginals; a discontinuous stochastic family has no equilibrium. [First-order real populations](FIRST_ORDER_MEAN_FIELD_GAMES.md) derive actual controlled-state marginals and mean consistency in a native W2 Lipschitz P2 flow with terminal-mean coupling. General nonlinear, multidimensional or diffusive consistency remains. |
| 20.07 | Mean-field Nash equilibrium. | Partial | [FiniteHistory](../OptimizationDynamics/Game/MeanField/FiniteHistory.lean) constructs a consistent stationary policy minimizing actual discounted return against every full-history representative-agent deviation. [Law-dependent finite MFGs](LAW_DEPENDENT_MFG.md) retain this actual frozen-population guarantee when both costs and transitions depend continuously on the normalized discounted population. Nonoptimal self-consistent policies have checked profitable deviations. General state/action spaces, nonlinear or diffusive time-dependent PDE games and finite-player approximation remain. |
| 20.08 | Mean-field equilibrium existence. | Partial | [FiniteExistence](../OptimizationDynamics/Game/MeanField/FiniteExistence.lean) constructs continuous additive-coupling equilibria on the original occupancy polytope. [FinitePotential](../OptimizationDynamics/Game/MeanField/FinitePotential.lean) constructs potential-minimizing policies without potential convexity or coupling continuity. [Law-dependent finite MFGs](LAW_DEPENDENT_MFG.md) derive actual optimal-value continuity, a closed optimal-occupancy graph and its compact-box Kakutani fixed point from original continuous costs, stochastic transitions and common strict discount; policy reconstruction supplies the full-history guarantee. Data need a continuous stochastic extension to all real population vectors. General measurable and PDE formulations remain. |
| 20.09 | Lasry–Lions monotonicity. | Partial | [FinitePotential](../OptimizationDynamics/Game/MeanField/FinitePotential.lean) derives non-strict finite Lasry–Lions pairing from a convex scalar potential on any population domain with the stated derivatives. [FiniteOccupancy](../OptimizationDynamics/Game/MeanField/FiniteOccupancy.lean) retains its strict global finite-vector criterion. Non-strict nonpotential and continuous-state/measure-space developments remain; non-strict monotonicity does not imply uniqueness. |
| 20.10 | Mean-field equilibrium uniqueness. | Partial | [FiniteExistence](../OptimizationDynamics/Game/MeanField/FiniteExistence.lean): A unique equilibrium population exists for continuous strictly Lasry–Lions-monotone coupling. Policy uniqueness and PDE solutions are not asserted. |
| 20.11 | Coupled HJB–Fokker–Planck systems. | Partial | [Constructed first-order real mean-field games](FIRST_ORDER_MEAN_FIELD_GAMES.md) use all native L² time controls, original almost-everywhere ODEs and unique absolutely continuous states, kinetic cost and terminal population-mean tracking. Arbitrary native real P2 initial laws construct actual controlled-state marginals, mean consistency, W2 Lipschitz population curves, attained own-population control values, coupled HJB and weak zero-diffusion Fokker–Planck equations for every real Schwartz test. Verification includes every original L² deviation and admissible physical state. Nonzero diffusion, nonlinear or multidimensional couplings, broader PDE regularity and stochastic games remain. |
| 20.12 | Variational mean-field games. | Partial | [FiniteExistence](../OptimizationDynamics/Game/MeanField/FiniteExistence.lean) gives exact equilibrium–VI equivalence. [FinitePotential](../OptimizationDynamics/Game/MeanField/FinitePotential.lean) differentiates an actual scalar population potential, proves every global potential minimum is an equilibrium, and proves equivalence under convexity on the occupancy polytope. Continuous-state and PDE variational formulations remain. |
| 20.13 | Potential mean-field games. | Partial | [Finite potential guide](FINITE_POTENTIAL_GAMES.md): actual scalar population energy with derivative equal to coupling gives a computed occupancy derivative, constructed global minimum and realizing equilibrium policy, including nonconvex potentials. Convexity gives the converse and non-strict monotonicity. General population-dependent dynamics and continuous-state/PDE potential games remain. |
| 20.14 | Mean-field optimal control. | Partial | [FiniteControl](../OptimizationDynamics/Game/MeanField/FiniteControl.lean) minimizes the actual aggregate discounted occupancy objective, derives the externality term from the coupling derivative, constructs a social-minimizing stationary policy and corrected-game equilibrium, and proves equivalence for convex social objectives. General time-dependent, population-dependent and continuous-state mean-field control remain. |
| 20.15 | Mean-field reinforcement learning. | Open | No mean-field reinforcement-learning convergence theorem is established; finite MFG equilibrium existence is separate from learning. |
| 20.16 | Mean-field fictitious play. | Partial | [Constructed weighted fictitious play](MEAN_FIELD_FICTITIOUS_PLAY.md): actual frozen-population occupancy best responses and realizing full-history-optimal policies, canonical averaging with weights 2/(n+2), preserved discounted mass and realized iterate policies. For original differentiable convex population potentials with a Lipschitz frozen derivative field, the actual path has O(1/n) potential error, O(1/K) full-history representative-agent deviation bounds at an actual iterate in [K,2K], and potential convergence to a constructed equilibrium value. A nonstationary congestion game derives all hypotheses and checks exact populations, finite-step potential and deviation gaps, and convergence to the independently computed value 15/8. Classical equal-weight schedules, nonpotential/nonsmooth/stochastic responses, population-dependent transitions and continuous-state/PDE learning remain. |
| 20.17 | Mean-field mirror descent. | Partial | [Constructed discounted mean-field mirror descent](MEAN_FIELD_MIRROR_DESCENT.md): The original quartic occupancy function has a computed native derivative, exact Bregman remainder and quadratic coercivity in the native maximum norm. Native compact attainment constructs every constrained prox; original frozen representative-agent costs drive the actual mirror path. Feasibility, discounted population mass and exact realizing policies are proved. Convex original potential and Lipschitz original frozen derivative give `O(1/n)` actual potential error, convergence to a constructed equilibrium value, and `O(1/√n)` last-iterate bounds against every original full-history representative-agent deviation. A controlled congestion game computes the nonstationary first prox and policy, value limit `2`, explicit rates and a positive finite-step deviation; zero steps stagnate. Nonpotential/nonsmooth/stochastic learning, population-dependent transitions, intrinsic measure geometry, continuous-state/PDE learning and policy convergence remain. |
| 20.18 | Finite-agent approximation. | Partial | [Native finite populations](FINITE_POPULATION_APPROXIMATION.md) construct actual self-inclusive empirical probabilities and original independent mixed profile laws for a static compact-state pairwise mean-field game. Every original continuous empirical observable has the population mean, exact native variance `Varμ(f)/N`, mean squared error at most `‖f‖²/N`, native Chebyshev deviation bounds and actual deviation probabilities tending to zero. The same constructed mean-field law gives the finite-player approximate Nash family. [Gaussian mean-feedback particles](GAUSSIAN_PARTICLE_CHAOS.md) separately establish actual unbounded interacting evolution and uniform-time fixed-coordinate chaos from the stationary Gaussian initial population. General controlled finite-agent models, nonlinear population costs and interactions, broader initial laws, empirical-law metric convergence and common noise remain. |
| 20.19 | Approximate Nash guarantees for finite populations. | Partial | [Original native finite-player losses](FINITE_POPULATION_APPROXIMATION.md) use continuous state costs and pairwise interactions with the actual self-inclusive empirical probability. Native product-law marginal and distinct-pair integration derive the exact diagonal correction for every native unilateral mixed deviation. Original compact continuous data construct one kernel-VI population law giving actual `Game.IsApproxNashEquilibrium (4‖k‖/N)` profiles for every positive population size, with vanishing error. A weighted two-state diagonal game has a checked strictly profitable deviation `1/(3N)`, ruling out exact Nash. Dynamic, controlled, nonlinear-population and common-noise finite-player games remain. |
| 20.20 | Lions derivatives. | Partial | [Actual real law lifts](LIONS_DERIVATIVES.md) construct native P2 laws from native L² random variables and a canonical L² realization of every original real P2 law. A coherent derivative contract uses actual native Fréchet derivatives in every realization over sample spaces in `Type`; it derives native square integrability and almost-everywhere law uniqueness. Original mean, second-moment and variance integrals have constructed gradients `1`, `2x` and `2(x-mean μ)`, with sum and scalar chain rules. A two-atom regression rejects a probability-weight first variation as a Lions spatial derivative. Vector/Hilbert states, higher calculus, a fixed atomless-reference equivalence and derivatives of nonlinear law dynamics remain. |
| 20.21 | Wasserstein differentiability. | Partial | [Actual transport differentiation](LIONS_DERIVATIVES.md) proves the native L² law map one-Lipschitz into the existing W2 metric using the original joint sampled coupling. Every native square-integrable displacement constructs an actual P2 push-forward path `μ.map(id+tV)` with W2 displacement at most `abs(t)‖V‖₂`. Coherent Lions derivatives give the actual scalar derivative `∫gV dμ` along that same path. Independent two-atom laws and energy polynomials verify dilation/translation and different mean/second-moment/variance behavior. General intrinsic tangent geometry, vector/Hilbert states, higher derivatives and arbitrary Wasserstein expansions remain. |
| 20.22 | Master equations. | Partial | [Actual first-order master values](FIRST_ORDER_MEAN_FIELD_GAMES.md) construct the attained original remaining-horizon L² control value `c/(1+c(T-t))/2 * (x-mean μ)²` for every native real P2 law. The existing coherent native Lions chain rule computes its spatial law derivative, and actual centered population feedback gives the original master transport integral. Native time/space derivatives verify the first-order master PDE and terminal coupling, with an actual consistent optimal population and original all-control verification. Nonzero diffusion, common noise, general nonlinear or multidimensional master equations, higher measure derivatives, general PDE regularity and master uniqueness remain. |
| 20.23 | Common-noise mean-field games. | Partial | `Game/MeanField/CommonNoiseLinearQuadratic.lean`: original canonical Wiener × arbitrary native real P2 initial probability, additive common-noise integral dynamics and quadratic terminal-mean tracking; constructed native conditional P2 populations and Markov kernels given the full common-history natural filtration, actual strongly progressive controls/states, all-original-feasible finite-expected-cost verification and a constructed coupled equilibrium. Optimal control classes and state paths for that fixed population are unique almost surely. General stochastic HJB/forward SPDEs, common-noise master equations, idiosyncratic diffusion, nonlinear or multidimensional games, running couplings, general equilibrium uniqueness, additional private randomization and finite-player limits remain. |

## 21. Distributed and decentralized optimization — P1

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 21.01 | Graph-based communication models. | Unassessed | — |
| 21.02 | Graph Laplacian spectral theory. | Unassessed | — |
| 21.03 | Time-varying communication graphs. | Unassessed | — |
| 21.04 | Joint connectivity conditions. | Unassessed | — |
| 21.05 | Push-sum consensus. | Unassessed | — |
| 21.06 | Gossip algorithms. | Unassessed | — |
| 21.07 | Asynchronous consensus. | Unassessed | — |
| 21.08 | Distributed gradient descent. | Unassessed | — |
| 21.09 | Gradient tracking. | Unassessed | — |
| 21.10 | EXTRA. | Unassessed | — |
| 21.11 | Exact diffusion. | Unassessed | — |
| 21.12 | Distributed ADMM. | Unassessed | — |
| 21.13 | Decentralized proximal methods. | Unassessed | — |
| 21.14 | Distributed stochastic optimization. | Unassessed | — |
| 21.15 | Federated averaging. | Unassessed | — |
| 21.16 | Client heterogeneity. | Unassessed | — |
| 21.17 | Communication compression. | Unassessed | — |
| 21.18 | Quantized optimization. | Unassessed | — |
| 21.19 | Byzantine-robust optimization. | Unassessed | — |
| 21.20 | Network games. | Unassessed | — |
| 21.21 | Distributed Nash equilibrium seeking. | Unassessed | — |
| 21.22 | Multi-agent consensus control. | Unassessed | — |

## 22. Geometry and manifold optimization — P1

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 22.01 | Riemannian metric calculus. | Unassessed | — |
| 22.02 | Riemannian exponential map. | Unassessed | — |
| 22.03 | Geodesic convexity. | Unassessed | — |
| 22.04 | Curvature comparison. | Unassessed | — |
| 22.05 | Parallel transport. | Unassessed | — |
| 22.06 | Vector transport. | Unassessed | — |
| 22.07 | Riemannian Hessians. | Unassessed | — |
| 22.08 | Riemannian gradient flows. | Unassessed | — |
| 22.09 | Riemannian Newton methods. | Unassessed | — |
| 22.10 | Riemannian stochastic gradients. | Unassessed | — |
| 22.11 | Riemannian trust-region methods. | Unassessed | — |
| 22.12 | Riemannian acceleration. | Unassessed | — |
| 22.13 | Riemannian variational inequalities. | Unassessed | — |
| 22.14 | Optimization on Hadamard spaces. | Unassessed | — |
| 22.15 | General information geometry. | Unassessed | — |
| 22.16 | Natural gradient invariance. | Unassessed | — |
| 22.17 | Fisher–Rao gradient flows. | Unassessed | — |
| 22.18 | Stiefel and Grassmann manifold optimization. | Unassessed | — |

## 23. Optimal transport and measure-valued optimization — P1/P2

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 23.01 | General Wasserstein metric construction. | Partial | [Measure gluing](WASSERSTEIN_GLUING.md) proves extended W1 triangles. [The W1 metric](WASSERSTEIN_ONE.md) proves separation for Borel probabilities on pseudo-extended metric spaces and constructs the genuine finite-first-moment W1 metric on second-countable standard-Borel metric settings, with exact original-cost distances, basepoint isometries, an isometric Dirac embedding and a weakly continuous native probability projection. The real unbundled cost requires explicit extended finiteness. [W2 geometry and its metric domain](WASSERSTEIN_TWO.md) prove the square-root triangle from actual gluing and Minkowski, W1 ≤ W2, separation and the genuine second-moment W2 metric. The squared metric is exactly the original quadratic cost, basepoints are isometric, actual Diracs embed isometrically, and the derived W1 inclusion is 1-Lipschitz with a weakly continuous native probability projection. [The unbundled weak bridge](../OptimizationDynamics/ForMathlib/Probability/Wasserstein/Weak.lean) additionally derives native weak convergence from vanishing extended W1 cost along countably generated filters without finite-moment assumptions. [Constructed transport limits and W1 completeness](WASSERSTEIN_ONE_COMPLETENESS.md) construct an actual native probability limit from summable original adjacent coupling costs, with original transport tail bounds and native weak convergence, and prove completeness of the existing finite-first-moment W1 metric when the state space is complete and second countable with Borel structure. The limit law and its finite moment are derived, without a probability-metric completeness assumption. [Constructed quadratic limits and W2 completeness](WASSERSTEIN_TWO_COMPLETENESS.md) also retain original quadratic mean tail bounds and prove completeness of the actual finite-second-moment W2 metric under the same complete-state hypotheses. Finite output moments are derived from original coupling costs. Reverse weak-plus-moment convergence criteria and general Wp geometry remain. |
| 23.02 | Coupling gluing lemma. | Checked | [Measure gluing](WASSERSTEIN_GLUING.md) constructs a joint measure retaining both adjacent pair marginals for finite compatible couplings, with only the final space standard Borel. This includes the usual probability/Polish setting, zero mass and empty spaces. Endpoint couplings transfer arbitrary measurable extended nonnegative triangular costs. [Countable adjacent probability gluing](COUNTABLE_COUPLING_GLUING.md) also constructs one law on ℕ→X retaining every original time marginal and adjacent pair coupling on a fixed standard Borel state space, using native disintegration and Ionescu–Tulcea trajectories. A nonstationary Gaussian regression derives unit increments at all times almost surely. No joint law, conditional kernel, positive-support assumption or optimal plan is supplied. Infinite-mass extensions and countable varying state spaces remain. |
| 23.03 | Optimal coupling existence. | Checked | [General measure transport](POLISH_TRANSPORT.md) constructs weakly compact fixed-marginal coupling sets and actual cost-minimizing probability measures on two complete second-countable Borel metric spaces for every lower-semicontinuous extended nonnegative cost. Native tightness, Prokhorov and proved lower semicontinuity of the actual integral discharge compactness and minimization. The original W1 and quadratic W2 infima are attained, including infinite moments and values; no optimizer or compact support is supplied. Finite real-cost array, exact Dirac and real-line quantile optima remain available. Signed-cost, non-Polish and infinite-mass extensions are not claimed. |
| 23.04 | Kantorovich duality. | Partial | [Finite Kantorovich duality](FINITE_KANTOROVICH.md) constructs feasible row/column potentials attaining the original finite real transport value for every nonnegative pair of equal finite mass, including zero rows/columns, zero mass, empty index types and signed costs. Weak duality, the greatest dual value, the exact weighted-slack gap and necessity/sufficiency of complementary potentials for an actual minimum are proved. The existing convex-duality engine is reused with its qualification discharged from original marginal data. [Basic](../OptimizationDynamics/ForMathlib/Probability/Wasserstein/Basic.lean) retains the easy measure-space Lipschitz expectation bound. General measure-space Kantorovich/Kantorovich–Rubinstein strong duality and dual attainment remain. |
| 23.05 | Brenier theorem. | Partial | [Original native Gaussian Brenier transport](GAUSSIAN_BRENIER.md) derives source absolute continuity, an actual continuous convex-gradient map to the given native real Gaussian target, original Monge/Kantorovich attainment, full native optimal-coupling uniqueness and almost-everywhere optimal-map uniqueness. Native marginal moments derive every original coupling's integrability and exact quadratic-cost gap; the actual extended transport infimum is `ENNReal.ofReal ((m₁−m₂)²+(s−t)²)`. Positive source and arbitrary nonnegative target standard deviations are allowed, including Dirac targets. Reflected and independent couplings have checked higher costs; a Dirac source cannot map to a nondegenerate Gaussian target. General absolutely continuous sources, arbitrary target laws, higher-dimensional Gaussian matrix transport and general multidimensional Brenier existence remain. |
| 23.06 | Entropic optimal transport. | Partial | [Entropic transport](ENTROPIC_TRANSPORT.md) constructs unique original finite objective minima for nonnegative equal finite masses and positive regularization, including zero rows/columns, with regularization bias and exact KL gaps. [Constructed positive scalings](SINKHORN.md) additionally derive positive factors from original full-support kernel/marginal data by native Brouwer and original mass equality. The original Gibbs kernel identifies the actual optimizer and proves its positivity and additive log potentials for strictly positive marginals. General measure entropy, extended costs and further support-dependent potential theory remain. |
| 23.07 | Sinkhorn convergence. | Partial | [Actual finite Sinkhorn scalings](SINKHORN.md) constructs original row/column updates, positive factors and exact respective marginal identities from finite strictly positive kernels, positive equal-mass marginals and any positive start. A derived common weight contracts actual factor-ratio spread and gives entrywise geometric bounds on both alternating plan sequences. For the original finite-cost Gibbs kernel and positive regularization, both actual sequences converge to the existing unique entropic optimizer, with no supplied scaling, contraction or optimum certificate. A nonstationary rational regression checks different intermediate marginal errors, exact next entries, the identified limit, an explicit all-iterate bound and failure at a zero start. Zero supports, general measure kernels, numerical stabilization, inexact updates and sharper constants remain. |
| 23.08 | Wasserstein geodesics. | Partial | [Constructed displacement geodesics](DISPLACEMENT_GEODESICS.md) selects an actual quadratic-optimal coupling and pushes it along affine line maps on complete second-countable real normed Borel states. Every second moment is derived, both endpoints are retained, and the original W2 metric has exact constant speed, Lipschitz and native weak continuity, with intrinsic rebasing. Arbitrary nonoptimal coupling curves have a checked failure of constant speed. [Actual anchored geometry](ANCHORED_WASSERSTEIN.md) additionally constructs generalized interpolations from glued optimal plans on separable real Hilbert states, with both endpoints and the exact original-W2 squared-distance defect. General Polish geodesic-state constructions remain. |
| 23.09 | Displacement convexity. | Partial | [Actual convex potential energies](DISPLACEMENT_GEODESICS.md) proves the extended integral inequality for nonnegative Borel measurable convex real potentials along constructed affine W2 geodesics on separable real Banach states, including infinite energies. [The anchored realization](ANCHORED_WASSERSTEIN.md) also derives interpolation closure and convexity of the actual finite-integral potential domain on real Hilbert states. Only original pointwise potential conditions are assumed. A nonnegative continuous nonconvex quartic has zero endpoint energies and positive midpoint energy along an actual optimal Dirac geodesic. Entropy, interaction energies and broader displacement/curvature hypotheses remain. |
| 23.10 | Wasserstein barycenters. | Partial | [Actual compact-state barycenters](WASSERSTEIN_BARYCENTERS.md) constructs finite-objective minimizers of the original weighted quadratic transport costs over the entire original second-moment measure domain on compact second-countable Borel metric states. Native weak compactness and derived plan-cost semicontinuity select actual compatible coupling families; constructed optimal competitor plans transfer optimality to the original objective. The exact existing W2 metric objective has an actual barycenter too. Nonnegative weights may be unnormalized or all zero, and the target family may be empty. A continuous interval regression derives a nonendpoint optimizer with independently known value 3/4 against every W2 law. Infinite target distributions, noncompact-state existence, uniqueness, structural characterization, stability and approximation remain. |
| 23.11 | Measure-valued variational inequalities. | Checked | [General native probability VIs](GENERAL_MEASURE_VARIATIONAL_INEQUALITIES.md): On a nonempty compact metric Borel state space, every original weak-to-uniform continuous state-cost field constructs an actual native probability satisfying the VI against every original native probability. Actual continuous-test-integral coordinates derive a compact convex image and its native inverse; the existing topological Ky Fan theorem supplies the original solution. Original continuous potential and interaction-kernel data derive field continuity and construct a solution without symmetry, monotonicity or potential assumptions. Native Dirac competitors give pointwise and almost-everywhere minimum-cost conditions and an attained state minimum. Strict native measure monotonicity gives full-law uniqueness. Independent interval data have nonsymmetric costs, a negative monotonicity pairing and two distinct solutions; a discontinuous population field has no solution. Original two-state diagonal costs derive strict pairing and identify the constructed unique uniform law. [Moment-energy VIs](MEASURE_VARIATIONAL_INEQUALITIES.md) retain exact energy gaps and feature-moment uniqueness. This checks the compact-state continuous-field theory; noncompact-state coercivity/moment constraints, further feasible measure constraints, weaker regularity and algorithms remain. |
| 23.12 | Extended free-energy functionals. | Partial | [Weak potential energies](POLISH_TRANSPORT.md) proves weak lower semicontinuity and closed sublevels of the actual extended nonnegative potential functional μ ↦ ∫⁻ V dμ for lower-semicontinuous V on native weak probabilities in the stated separable pseudo-metrizable setting with measurable opens, including infinite values. [Constructed displacement curves](DISPLACEMENT_GEODESICS.md) also derive displacement convexity for actual nonnegative convex potential integrals on real Banach states. [The anchored realization](ANCHORED_WASSERSTEIN.md) derives closure and real convexity of the actual finite-potential domain, with explicit integrability conditions. Extended entropy, interaction energies, coercivity and their combined domains remain. [Constructed potential steps](POTENTIAL_JKO.md) use a quadratic upper bound to derive finite integrals at every original P2 competitor and actual unique JKO minimizers. [Actual extended-potential JKO](EXTENDED_JKO.md) constructs unique minimizers for continuous nonnegative convex real point potentials with arbitrary growth, including infinite-energy input measures; the objective retains actual infinite values on the entire original P2 domain. The original real JKO API is preserved by an exact equivalence under its quadratic bound. Hard point-potential domains, signed/entropy/interaction energies remain. |
| 23.13 | JKO minimizer existence. | Partial | [JKO](../OptimizationDynamics/Dynamics/OptimalTransport/JKO.lean) defines actual minimizing steps and proves dissipation and total displacement conditional on those steps. [The metric bridge](../OptimizationDynamics/Dynamics/OptimalTransport/Metric.lean) identifies this exact objective with squared distance on the constructed W2 metric and explicitly covers the entire original second-moment measure set. [Constructed potential steps](POTENTIAL_JKO.md) now give actual unique original JKO minimizers on separable real Hilbert states for continuous nonnegative convex potentials with a quadratic upper bound, by pushing the input through the existing proved point prox and comparing against constructed optimal plans for every original feasible measure. All moment, integrability and measurability conditions are derived; no measure minimizer or W2 completeness is supplied. [Actual extended-potential JKO](EXTENDED_JKO.md) removes growth bounds and input-energy finiteness for continuous nonnegative convex real potentials, proving finite output energy, attainment and uniqueness over all original measures. A heavy-tailed P2 probability has checked infinite quartic energy, a finite-energy actual update, and a real Bochner-default optimizer that fails the extended problem. [Compact-state JKO](COMPACT_JKO.md) constructs actual minimizers for arbitrary weakly lower-semicontinuous nonnegative extended functionals on compact second-countable metric states, by minimizing the lifted energy and quadratic cost over joint laws with varying first marginal. One finite-energy competitor gives finite output energy and objective without convexity or finite input energy. A nonconvex hard-constraint regression derives weak lower semicontinuity, proves two distinct exact minimizers from an infinite-energy input and classifies all minimizers. [Coercive JKO](COERCIVE_JKO.md) also constructs finite minimizers on complete second-countable Borel metric states from weak lower semicontinuity and weakly compact finite original energy sublevels, plus one finite-energy P2 competitor. Marginal tightness and Prokhorov derive penalized compactness; finite actual plan cost derives the output moment. A noncompact real-line regression derives all energy hypotheses, constructs a finite minimizer from infinite input energy, and checks all minima and their exact attained value. Signed energies, actual entropy/interaction hypotheses, broader penalty-based coercivity and continuum limits remain. |
| 23.14 | JKO continuum limits. | Partial | [Limit](../OptimizationDynamics/Dynamics/MinimizingMovement/Limit.lean) constructs continuum limits in complete compatible anchored metric geometries for finite energies with the stated convexity, epigraph and slope assumptions. [Constructed Hilbert W2 anchored geometry](ANCHORED_WASSERSTEIN.md) now supplies actual glued interpolations and original-step discrete EVIs, with finite-potential domain convexity derived from the original potential. [Potential JKO minimizers](POTENTIAL_JKO.md) are constructed uniquely for the stated continuous nonnegative convex quadratic-growth potential class. [Extended potential steps](EXTENDED_JKO.md) also construct unique actual minimizers without growth bounds or finite input energy. [W2 completeness](WASSERSTEIN_TWO_COMPLETENESS.md) is proved on complete second-countable Borel metric states. General entropy/interaction minimizer existence and a general Wasserstein continuum limit with discharged energy and slope hypotheses remain. |
| 23.15 | Wasserstein gradient flows. | Partial | [EVI](../OptimizationDynamics/Dynamics/MinimizingMovement/EVI.lean) and [Limit](../OptimizationDynamics/Dynamics/MinimizingMovement/Limit.lean) provide metric EVI contraction and constructed flows under explicit geometric/energy assumptions. [Constructed Hilbert W2 anchored geometry](ANCHORED_WASSERSTEIN.md) supplies the compatible geometry and original-step discrete EVI. [Potential JKO steps](POTENTIAL_JKO.md) are actual unique minimizers for the stated original potential class. [Compact](COMPACT_JKO.md) and [coercive](COERCIVE_JKO.md) JKO developments supply actual minimizers for the documented general nonnegative weakly lower-semicontinuous classes, including nonconvex hard functionals. [W2 completeness](WASSERSTEIN_TWO_COMPLETENESS.md) is proved separately. Corresponding continuum flows with discharged energy and slope hypotheses, broader energies and diffusion/energy identification remain. |
| 23.16 | Evolution variational inequalities in metric spaces. | Partial | [EVI](../OptimizationDynamics/Dynamics/MinimizingMovement/EVI.lean) proves contraction/uniqueness for integrated metric EVIs. [Limit](../OptimizationDynamics/Dynamics/MinimizingMovement/Limit.lean) constructs flows for finite lower-bounded energies with closed epigraphs, nonnegative curvature and finite initial slope in complete compatible anchored geometries. [The actual W2 discrete EVI](ANCHORED_WASSERSTEIN.md) reuses the metric theorem on constructed Hilbert Wasserstein geometry; for nonnegative convex potentials, domain closure and convexity follow from original pointwise hypotheses. Extended energies and more general curvature/domain hypotheses remain. |
| 23.17 | Fokker–Planck identification. | Partial | [Actual first-order population identification](FIRST_ORDER_MEAN_FIELD_GAMES.md) constructs the native W2 Lipschitz real P2 law curve of original optimal controlled trajectories. Differentiation under the original law, with domination derived from native P2 integrability and Schwartz bounds, identifies its weak Fokker–Planck equation with zero diffusion and its own current-law feedback. An actual compactly supported Schwartz test has computed nonzero derivative. Nonzero diffusion and identification from stochastic dynamics or variational Wasserstein gradient flows remain. |
| 23.18 | Langevin invariant measures. | Open | A constructed Langevin diffusion and a proved invariant Gibbs law remain. The [synchronous ULA estimate](../OptimizationDynamics/Convergence/Langevin/Synchronous.lean) is only a same-noise pathwise contraction. |
| 23.19 | Langevin discretization bias. | Open | Langevin discretization bias against a constructed continuous-time invariant law remains; same-noise iterate contraction is not a bias bound. |
| 23.20 | Nonasymptotic sampling guarantees. | Partial | [Identified Gaussian Gibbs sampling](GAUSSIAN_GIBBS_SAMPLING.md): Original real quadratic potential data derive the finite positive Lebesgue normalizer and identify the native Gaussian Gibbs target. Original calibrated fresh-noise kernels and native Ionescu–Tulcea trajectories derive every actual point-started Gaussian marginal. Existing Gaussian Brenier optimality over all original native couplings gives the exact quadratic W2 sampling error and a geometric squared-cost bound, including time zero and zero contraction; strict contraction gives native weak convergence to the original target. Independent nonstationary means, variances and costs are computed. Threshold contraction retains Dirac laws despite target invariance, and incorrect noise calibration fails invariance of the intended target. No normalization, invariant-law, marginal or error certificate is supplied. General nonquadratic or higher-dimensional targets, broader initial laws, other samplers and empirical-average concentration remain. |
| 23.21 | Particle approximation schemes. | Partial | [Original Gaussian particle approximation](GAUSSIAN_PARTICLE_CHAOS.md) identifies actual empirical-mean finite-particle rows with the original law-dependent population row at the native empirical probability. The original nonlinear population iterates from the Gaussian remain that law. Actual interacting marginals have a computed Gaussian common-shift mixture, with uniform-in-time `O(N⁻¹ᐟ²)` original projected W1 error for strict feedback and native fixed-coordinate weak convergence along every time schedule. The positive-scale target also has the existing original quadratic Gibbs identification. General nonlinear/state-dependent or controlled schemes, nonstationary and non-Gaussian populations, continuous-time approximation, path-space chaos and empirical-law concentration remain. |
| 23.22 | Schrödinger bridge problems. | Partial | [Constructed native finite path bridges](SCHRODINGER_BRIDGES.md): Positive original native reference and endpoint laws on finite endpoint/interior path spaces construct an actual full-path probability and positive endpoint density. Exact native KL identification and original finite scaling derive native KL Pythagoras, global minimality and full-path uniqueness against every original feasible probability, including zero-atom and non-Markov competitors. Original positive initial/transition data define a native composition-product Markov reference; derived backward expectations give stochastic Doob rows whose actual native law is the unique bridge. Independent two-state calculations identify the constructed law and conditional interior mass; a feasible non-Markov perturbation retains the endpoint joint law but has strictly larger native KL. General/infinite path spaces, zero-support reference/endpoint laws, continuous-time diffusion bridges, general multi-step Markov presentations and algorithmic convergence remain. |
| 23.23 | Wasserstein distributionally robust optimization. | Partial | [Finite native Wasserstein robust duality](WASSERSTEIN_ROBUST.md): Original native probability mass, an arbitrary payoff and a finite nonnegative radius construct a worst-case probability in the actual W1 ball, a minimizing nonnegative multiplier and an exact finite row-max potential. Exact native/matrix coupling identification and the existing attained Sion theorem derive feasibility, both global comparisons, equality of attained values and complementary slackness for the actual native W1 cost. Radius zero and zero source atoms are included; no optimizer, dual-feasibility or Lipschitz-bound certificate is supplied. Original two-point laws compute exact distances, a worst-case payoff 1/4 and selected multiplier 1, plus a nonuniform source and the zero-radius singleton ball. Continuous-state/noncompact ambiguity sets, unbounded payoffs, other Wasserstein orders and statistical/numerical guarantees remain. |

## 24. PDE-constrained optimization — P2

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 24.01 | Sobolev-space control formulations. | Partial | [Concrete Sobolev control](SOBOLEV_ELLIPTIC_CONTROL.md) uses native complex L² loads and H² tempered distributions on finite-dimensional Euclidean space, with arbitrary real Hilbert controls. The original Laplacian identifies `I-(2π)⁻²Δ` with the Bessel potential, constructs unique native H² states and both inverse coordinate identities, and derives an actual constrained optimum for H² tracking. Bounded domains, H¹ weak formulations, traces, boundary data and physical L² tracking remain. |
| 24.02 | Weak PDE solution interfaces. | Partial | [Variational](../OptimizationDynamics/PDE/Elliptic/Variational.lean) constructs unique weak solutions for every continuous-dual load of a bounded coercive bilinear form on a real Hilbert space, with stability and a transposed adjoint solver. [Bessel](../OptimizationDynamics/PDE/Elliptic/Bessel.lean) additionally constructs native H² solutions of the original whole-space distributional equation `(I-(2π)⁻²Δ)y=f` from complex L² loads, unique among all tempered distributions. Boundary-value, nonlinear and noncoercive equations remain. |
| 24.03 | Elliptic PDE control. | Partial | [Elliptic](../OptimizationDynamics/OptimalControl/Elliptic.lean) constructs weak state and adjoint solutions for abstract coercive equations. [Sobolev](../OptimizationDynamics/OptimalControl/Sobolev.lean) constructs actual native H² states and a unique regularized optimum for the original whole-space PDE `(I-(2π)⁻²Δ)y=f+Bu`, with H² state tracking and any nonempty closed convex real Hilbert control set. Boundary conditions, physical L² tracking and more general elliptic operators remain. |
| 24.04 | Parabolic PDE control. | Open | Parabolic controlled-state well-posedness, evolution-space regularity, and the backward PDE adjoint remain. |
| 24.05 | Hyperbolic PDE control. | Open | Controlled hyperbolic PDE solutions, admissible controls and optimality remain; existing scalar transport comparison is not a hyperbolic control theorem. |
| 24.06 | Control-to-state regularity. | Partial | [Elliptic](../OptimizationDynamics/OptimalControl/Elliptic.lean) constructs the abstract weak map and derivative with inverse-coercivity stability. [Sobolev](../OptimizationDynamics/OptimalControl/Sobolev.lean) additionally derives native H² regularity from original L² forcing, the actual Bessel-H²-coordinate Fréchet derivative `B`, and H² state stability with constant `‖B‖` for the concrete whole-space elliptic PDE. Bounded-domain, nonlinear and evolution regularity remain. |
| 24.07 | PDE adjoint equations. | Partial | [Variational](../OptimizationDynamics/PDE/Elliptic/Variational.lean) constructs the transposed weak solver and proves state–adjoint duality for nonsymmetric forms. [Elliptic](../OptimizationDynamics/OptimalControl/Elliptic.lean) constructs the adjoint for the actual observation residual. Concrete PDE and evolution adjoints remain. |
| 24.08 | Reduced functional derivatives. | Partial | [Elliptic](../OptimizationDynamics/OptimalControl/Elliptic.lean) computes the abstract reduced derivative through the constructed weak adjoint. [Sobolev](../OptimizationDynamics/OptimalControl/Sobolev.lean) computes the actual scalar reduced derivative for the original whole-space elliptic PDE and H² tracking, using equality of the original cost for every native H² feasible state. Physical L² tracking, concrete PDE adjoint identification and general nonlinear/evolution derivatives remain. |
| 24.09 | Distributed and boundary controls. | Partial | [Sobolev control](SOBOLEV_ELLIPTIC_CONTROL.md) realizes distributed forcing by original bounded real maps into native complex L² loads, with constructed actual H² states and optimal controls. An interval-indicator actuator has its norm and actual constrained optimizer derived from original Lebesgue data. The earlier abstract weak module allows continuous-dual loads. Boundary trace/actuator construction and bounded-domain realizations remain. |
| 24.10 | State-constrained PDE optimization. | Partial | [Physical Sobolev state constraints](SOBOLEV_STATE_CONSTRAINTS.md) compute original Schwartz moments of the actual whole-space H² solution of `I-(2π)⁻²Δ`. Positive regularization constructs a unique original feasible-pair optimum for any family of moments with a feasible control, on closed convex real Hilbert control sets. Finite families with an original strictly feasible control construct nonnegative complementary multipliers, a computed Lagrangian VI and physical feasible-pair quadratic growth; unrestricted controls have zero continuous-dual Lagrangian derivative. Pointwise state constraints, bounded-domain traces, physical L² tracking, PDE adjoint realization and infinite-dimensional constraint multipliers remain. |
| 24.11 | PDE optimality systems. | Partial | [Elliptic](../OptimizationDynamics/OptimalControl/Elliptic.lean) proves the abstract weak state–adjoint variational inequality. [Sobolev](../OptimizationDynamics/OptimalControl/Sobolev.lean) additionally proves a computed control VI equivalent to original feasible-pair global optimality for the concrete whole-space elliptic equation with H² tracking, with constructed physical state and optimizer. [Physical state constraints](SOBOLEV_STATE_CONSTRAINTS.md) add original Schwartz moments, computed constraint derivatives and complementary finite multipliers under strict physical feasibility. A concrete PDE adjoint, nonlinear, evolution and pointwise state-constrained systems remain. |
| 24.12 | Infinite-dimensional optimal control. | Partial | [LinearQuadratic](../OptimizationDynamics/OptimalControl/LinearQuadratic.lean), [Elliptic](../OptimizationDynamics/OptimalControl/Elliptic.lean) and [concrete Sobolev control](SOBOLEV_ELLIPTIC_CONTROL.md) construct unique regularized optimal controls on nonempty closed convex sets in arbitrary real Hilbert spaces, without compactness or finite dimension. The Sobolev theorem retains the original whole-space differential constraint and H² tracking cost. General dynamical and nonlinear infinite-dimensional control remains. |
| 24.13 | PDE-constrained Nash games. | Partial | [PDE Nash games](PDE_NASH_GAMES.md) constructs finite-player coercive weak state–adjoint Nash systems on nonempty closed convex real Hilbert control sets, with common observation, separate targets and common positive regularization. The native whole-space Sobolev realization constructs actual H² states for `(I-(2π)⁻²Δ)y=f+ΣᵢBᵢuᵢ`, with H² tracking, computed unilateral derivatives and VIs equivalent to every original feasible-pair deviation. General observations, nonpotential games, nonlinear/evolution equations, shared/state constraints, concrete spatial PDE adjoints and Nash uniqueness remain. |
| 24.14 | Shape optimization. | Partial | `OptimalControl/IntervalShape.lean`: original moving intervals `(0,l)`, `l∈[3/2,3]`, with classical Dirichlet Poisson states; native PDE/state uniqueness on the physical domain, original open-domain tracking integral and volume penalty, actual reference-domain bijections, material/Eulerian derivatives and differentiated moving-boundary PDE, and a constructed unique optimal length compared against every original classical feasible pair. General or multidimensional shapes, weak Sobolev/traces, general shape existence, adjoint/Hadamard sensitivity and algorithms remain. |
| 24.15 | Topology optimization. | Partial | [Physical two-cell material design](TWO_CELL_MATERIAL_DESIGN.md) constructs original positive-coefficient Poisson transmission states, derives their actual weak physical equation and compliance integral, and constructs global density and binary optima against every original piecewise classical feasible design-state pair. Native physical volume constraints give unique equal-density optima; at half-volume budget exactly two reflected binary layouts minimize, with a strict computed density advantage. [Native material sensitivity](../OptimizationDynamics/OptimalControl/MaterialDesign/Sensitivity.lean) derives state and compliance derivatives for every original positive-parameter feasible family, actual differentiated cell/interface/weak equations, negative gradient-energy cost sensitivity and fixed-volume density-transfer derivatives. This is a finite-cell box extension under declared linear phase interpolation and a positive lower phase. General material/topology function spaces, homogenized or continuum relaxed existence, weak states/traces, general material sensitivity, nonlinear phase laws, arbitrary cell families, void/topology limits and algorithms remain. |
| 24.16 | Galerkin discretization. | Partial | [Galerkin](../OptimizationDynamics/PDE/Elliptic/Galerkin.lean) constructs discrete weak solutions on every complete linear trial space, proves Galerkin orthogonality and Céa best approximation with constant `‖a‖/c`, without symmetry. Concrete element spaces and approximation estimates remain. |
| 24.17 | Finite-element optimization error bounds. | Partial | [Galerkin](../OptimizationDynamics/PDE/Elliptic/Galerkin.lean) proves state best approximation; [LinearQuadratic](../OptimizationDynamics/OptimalControl/LinearQuadratic.lean) bounds control error by the actual continuous/discrete tracking-gradient discrepancy divided by the positive regularization. Concrete finite-element interpolation rates and their PDE-control instantiation remain. |
| 24.18 | Mesh-independent convergence. | Partial | [Galerkin optimization](GALERKIN_OPTIMIZATION.md) constructs actual projected-gradient tracking controls and a discrete optimum on every complete trial subspace of the original coercive weak form. Original load, observation, forcing and positive regularization derive both a geometric rate and an anchor-data prefactor independent of the trial space, in a fixed Hilbert control norm. An infinite-dimensional ℓ² regression has growing finite trial spaces, different coarse/refined optimizers and different actual second iterates with the same bound. Concrete Sobolev/finite-element realizations, coordinate norms, inexact solves, nonlinear and evolution problems remain. |

## 25. Control-theoretic analysis of algorithms — P1

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 25.01 | General LTI state-space systems. | Unassessed | — |
| 25.02 | Transfer functions. | Unassessed | — |
| 25.03 | Schur and Hurwitz stability. | Unassessed | — |
| 25.04 | Discrete and continuous Lyapunov equations. | Unassessed | — |
| 25.05 | Dissipativity theory. | Unassessed | — |
| 25.06 | Passivity theory. | Unassessed | — |
| 25.07 | Small-gain theorem. | Unassessed | — |
| 25.08 | Circle criterion. | Unassessed | — |
| 25.09 | Integral quadratic constraints. | Unassessed | — |
| 25.10 | Dynamic IQC filters. | Unassessed | — |
| 25.11 | Kalman–Yakubovich–Popov lemma. | Unassessed | — |
| 25.12 | Linear matrix inequalities. | Unassessed | — |
| 25.13 | Robust stability certificates. | Unassessed | — |
| 25.14 | Explicit gradient descent IQC certificates. | Unassessed | — |
| 25.15 | Heavy-ball stability certificates. | Unassessed | — |
| 25.16 | Nesterov stability certificates. | Unassessed | — |
| 25.17 | Extragradient stability certificates. | Unassessed | — |
| 25.18 | Stochastic algorithm stability certificates. | Unassessed | — |
| 25.19 | Feedback interconnection of optimization algorithms. | Unassessed | — |
| 25.20 | Automated Lyapunov certificate verification. | Unassessed | — |
| 25.21 | Feedback optimization of physical systems. | Unassessed | — |

## 26. Bridges between research fields — P0

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 26.01 | Optimization ↔ subdifferential inclusions. | Partial | [Convex](../OptimizationDynamics/Prox/Convex.lean): Unconditional global Fermat equivalence between a feasible global minimum and zero in the existing supporting-inequality subdifferential. [SubdifferentialCalculus](../OptimizationDynamics/Prox/SubdifferentialCalculus.lean): Constructed multiplier optimality and qualified nonsmooth sum/chain rules on distinct effective domains. General nonconvex limiting-subdifferential formulations remain. |
| 26.02 | Nash equilibrium ↔ variational inequalities. | Unassessed | — |
| 26.03 | Generalized Nash ↔ quasi-variational inequalities. | Unassessed | — |
| 26.04 | Potential games ↔ scalar optimization. | Unassessed | — |
| 26.05 | Static games ↔ single-stage stochastic games. | Unassessed | — |
| 26.06 | MDPs ↔ single-agent Markov games. | Unassessed | — |
| 26.07 | Cooperative Markov games ↔ centralized MDPs under shared information. | Unassessed | — |
| 26.08 | Deterministic control ↔ controlled transition kernels. | Partial | [FiniteKernel](../OptimizationDynamics/Probability/FiniteKernel.lean): Deterministic finite transitions convert to measurable controlled kernels, with integral agreement. |
| 26.09 | Optimal control ↔ trajectory-space optimization. | Unassessed | [FiniteHorizon](../OptimizationDynamics/OptimalControl/FiniteHorizon.lean): Attained optimization over finite-horizon feedback costs; general trajectory-space formulations remain open. |
| 26.10 | Bellman equations ↔ fixed-point problems. | Partial | [Basic](../OptimizationDynamics/DecisionProcess/Finite/Basic.lean): Finite discounted policy and optimality values constructed by Banach. |
| 26.11 | MDP optimality ↔ occupancy measure optimization. | Partial | [Occupancy](../OptimizationDynamics/DecisionProcess/Finite/Occupancy.lean): Constructed optimal policy gives an attained occupancy LP optimum and Bellman cost lower bound. |
| 26.12 | Markov best responses ↔ Bellman optimality. | Partial | [Basic](../OptimizationDynamics/Game/Stochastic/Basic.lean): Exact induced-MDP evaluation and coupled Bellman characterization of stationary perfection. |
| 26.13 | Policy mirror descent ↔ Bregman proximal methods. | Unassessed | — |
| 26.14 | Natural policy gradient ↔ Fisher geometry. | Unassessed | — |
| 26.15 | Replicator dynamics ↔ entropic mirror flows. | Unassessed | — |
| 26.16 | Stochastic approximation ↔ perturbed dynamical systems. | Unassessed | — |
| 26.17 | No-regret learning ↔ correlated equilibrium. | Unassessed | — |
| 26.18 | Differential games ↔ Hamilton–Jacobi–Isaacs systems. | Unassessed | — |
| 26.19 | HJB equations ↔ dynamic programming. | Unassessed | — |
| 26.20 | Langevin dynamics ↔ Wasserstein gradient flows. | Unassessed | — |
| 26.21 | Mean-field control ↔ measure-space optimization. | Unassessed | — |
| 26.22 | Algorithm convergence ↔ feedback stability. | Unassessed | — |

## 27. Research library infrastructure — P0

| ID | Research topic | Status | Evidence and remaining scope |
| --- | --- | --- | --- |
| 27.01 | Audit existing upstream formalizations. | Partial | [Upstream audit](UPSTREAM_COMPATIBILITY.md): Exact revisions and licenses checked for the adopted fixed-point dependency and ported Schauder/KKM modules; all 354 dependency declarations are semantically audited. Other projects have toolchain or statement-inventory inspection only, as documented per project. |
| 27.02 | Establish compatible dependencies across Lean projects. | Partial | [Upstream audit](UPSTREAM_COMPATIBILITY.md): The pinned harfe fixed-point dependency compiles unchanged on Lean/mathlib v4.34.1 while preserving the exact root mathlib revision. Selected Schauder and KKM sources from newer toolchains are ported locally. Compatibility of the other candidate libraries remains unestablished. |
| 27.03 | Avoid duplicate mathematical definitions. | Partial | Reuses the existing simplex, mathlib PMF/kernel/trajectory and hemicontinuity objects, static mixed minimax, and the repository's existing weak-space/reflexivity calculus. [WeakExistence](../OptimizationDynamics/VI/WeakExistence.lean) and [CoerciveExistence](../OptimizationDynamics/VI/CoerciveExistence.lean) use the existing pairwise pseudomonotonicity predicate and Stampacchia/Minty solution interfaces. |
| 27.04 | Upstream reusable `ForMathlib` results. | Unassessed | — |
| 27.05 | Unify cost and reward sign conventions. | Partial | [Basic](../OptimizationDynamics/DecisionProcess/Finite/Basic.lean): All new models minimize costs; no global migration of existing APIs. |
| 27.06 | Unify finite and measurable probability interfaces. | Partial | [FiniteKernel](../OptimizationDynamics/Probability/FiniteKernel.lean): Simplex-to-PMF conversion, transition kernels, and finite-expectation/integral identity. |
| 27.07 | Unify trajectory and policy interfaces. | Partial | [ControlledProcess](../OptimizationDynamics/Probability/ControlledProcess.lean): Controlled state-trajectory kernels and finite stationary-policy interfaces; general information structures remain open. |
| 27.08 | Separate environment time from algorithm time. | Partial | [ValueIteration](../OptimizationDynamics/Convergence/DecisionProcess/ValueIteration.lean): Environment visitation time and algorithm iteration counts are separate arguments and modules. |
| 27.09 | Separate existence from conditional convergence. | Partial | [Fixed-point guide](FIXED_POINTS.md), [Fink existence](../OptimizationDynamics/Game/Stochastic/StateDependentExistence.lean), and [finite mean-field existence](../OptimizationDynamics/Game/MeanField/FiniteExistence.lean): Equilibria and policies are constructed independently of convergence claims. General measurable and PDE results remain separate. |
| 27.10 | Separate exact and approximate solutions. | Partial | [Basic](../OptimizationDynamics/Game/Stochastic/Basic.lean): Distinct exact and approximate stationary perfection predicates. |
| 27.11 | Distinguish weak, strong and distributional convergence. | Unassessed | — |
| 27.12 | Add equilibrium existence taxonomy. | Unassessed | — |
| 27.13 | Add control and policy taxonomy. | Partial | [ValueIteration](../OptimizationDynamics/Convergence/DecisionProcess/ValueIteration.lean): Adds discounted MDP/game problem keys and value-iteration, policy-evaluation, policy-iteration algorithm keys. |
| 27.14 | Add sample and communication complexity taxonomy. | Unassessed | — |
| 27.15 | Track full versus restricted literature statements. | Partial | [FiniteOccupancy](../OptimizationDynamics/Game/MeanField/FiniteOccupancy.lean): Provenance records and guide identify finite/stationary restrictions and the adapted mean-field statement. |
| 27.16 | Track assumptions not discharged by existing APIs. | Partial | [ControlledProcess](../OptimizationDynamics/Probability/ControlledProcess.lean): Guide and this ledger distinguish constructed objects, conditional uniqueness, and unproved generalizations. |
| 27.17 | Add checked cross-field examples. | Partial | [FiniteKernel](../OptimizationDynamics/Probability/FiniteKernel.lean): DecisionProcesses regression module checks control, MDP, occupancy, mixed minimax, and measure conversion. |
| 27.18 | Add researcher-specific import guides. | Partial | [Basic](../OptimizationDynamics/DecisionProcess/Finite/Basic.lean): DECISION_PROCESSES.md lists narrow imports, conventions, and statement scope. |
| 27.19 | Add theorem dependency graphs. | Unassessed | — |
| 27.20 | Add formalization blueprints for major developments. | Partial | [ControlledProcess](../OptimizationDynamics/Probability/ControlledProcess.lean): This itemized ledger and the dependency sequence below cover the research program. |
| 27.21 | Add regression tests for cross-field equivalences. | Unassessed | — |
| 27.22 | Maintain axiom audits and statement pinning. | Partial | [Basic](../OptimizationDynamics/DecisionProcess/Finite/Basic.lean): Existing audit reused; new headline contracts added to pinned.txt. |
| 27.23 | Develop reusable numerical certificate interfaces. | Unassessed | — |
