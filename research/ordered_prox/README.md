# Ordered spectral prox research

An exact structural solver for the collinear, rank-one specialization of ATG
Theorem B.1, with a classical cumulative-entropy/PAVA interpretation and a
certified mixed-precision logit stage. A separate finite rational codec now
includes the entire grid-output error and a complete output packet. PAVA and cumulative paired entropy are
established; no priority claim is made for those ingredients.

From the repository root, with the pinned NumPy/SciPy requirements:

```sh
python3 -m unittest discover -s research/ordered_prox -p 'test_*.py' -v
python3 research/ordered_prox/benchmark.py
python3 research/ordered_prox/verify.py research/ordered_prox/results/ordered_frontiers.json
python3 research/ordered_prox/benchmark_codec.py
python3 research/ordered_prox/verify_codec.py research/ordered_prox/results/rational_frontiers.json
python3 research/ordered_prox/benchmark_learning.py
python3 research/ordered_prox/verify_learning.py research/ordered_prox/results/learning_frontiers.json
python3 research/ordered_prox/finite_lower.py
python3 research/ordered_prox/verify_finite_lower.py research/ordered_prox/results/finite_law_adversaries.json
python3 research/ordered_prox/benchmark_lazy.py
python3 research/ordered_prox/verify_lazy.py research/ordered_prox/results/lazy_frontiers.json
python3 research/ordered_prox/benchmark_hybrid.py
python3 research/ordered_prox/verify_hybrid.py research/ordered_prox/results/hybrid_frontiers.json
python3 -m pip install -r research/ordered_prox/requirements-mpfr.txt
python3 research/ordered_prox/benchmark_mpfr.py
python3 research/ordered_prox/verify_mpfr.py research/ordered_prox/results/mpfr_frontiers.json
python3 research/ordered_prox/benchmark_shared.py
python3 research/ordered_prox/verify_shared.py research/ordered_prox/results/shared_frontiers.json
python3 research/ordered_prox/adaptive_attack.py
python3 research/ordered_prox/verify_adaptive_attack.py research/ordered_prox/results/shared_adaptive_attack.json
python3 research/ordered_prox/reuse_attack.py
python3 research/ordered_prox/verify_reuse_attack.py research/ordered_prox/results/reuse_adversaries.json
python3 research/ordered_prox/benchmark_uniform.py
python3 research/ordered_prox/verify_uniform.py research/ordered_prox/results/uniform_frontiers.json
python3 research/ordered_prox/causal_pep.py
python3 research/ordered_prox/verify_causal_pep.py research/ordered_prox/results/causal_pep.json
python3 research/ordered_prox/benchmark_causal_pep.py
python3 research/ordered_prox/verify_causal_pep.py research/ordered_prox/results/causal_pep_resources.json
python3 research/ordered_prox/tracking_attack.py
python3 research/ordered_prox/verify_tracking.py research/ordered_prox/results/tracking_adversaries.json
python3 research/ordered_prox/expert_tracking.py
python3 research/ordered_prox/verify_expert_tracking.py research/ordered_prox/results/expert_tracking.json
python3 research/ordered_prox/periodic_pep.py
python3 research/ordered_prox/verify_causal_pep.py research/ordered_prox/results/periodic_pep.json
python3 research/ordered_prox/benchmark_periodic_pep.py
python3 research/ordered_prox/verify_periodic_pep.py research/ordered_prox/results/periodic_pep_resources.json
lake env lean --run research/ordered_prox/ExportPeriodic.lean > /tmp/periodic_lean_traces.json
python3 -S research/ordered_prox/verify_periodic_trace.py /tmp/periodic_lean_traces.json
python3 -S research/ordered_prox/geometric_pep.py
python3 -S research/ordered_prox/verify_geometric_pep.py research/ordered_prox/results/geometric_pep.json
python3 -S research/ordered_prox/geometric_response.py
python3 -S research/ordered_prox/verify_geometric_response.py research/ordered_prox/results/geometric_response.json
python3 research/ordered_prox/benchmark_geometric_pep.py
python3 -S research/ordered_prox/verify_geometric_resources.py research/ordered_prox/results/geometric_pep_resources.json
python3 -S research/ordered_prox/dyadic_pep.py
python3 -S research/ordered_prox/verify_dyadic_pep.py research/ordered_prox/results/dyadic_pep.json
python3 research/ordered_prox/benchmark_dyadic_pep.py
python3 -S research/ordered_prox/verify_dyadic_resources.py research/ordered_prox/results/dyadic_pep_resources.json
lake build --wfail OptimizationDynamics.Complexity.Precision.DyadicBracket
lake build --wfail OptimizationDynamicsTest.DyadicPEP
lake build --wfail OptimizationDynamics.Dynamics.OnlineLearning.GeometricScalar
lake build --wfail OptimizationDynamics.Dynamics.OnlineLearning.GeometricBellman
lake build --wfail OptimizationDynamics.Convergence.OnlineLearning.GeometricPerturbation
lake build --wfail OptimizationDynamicsTest.GeometricPerturbation
lake build --wfail OptimizationDynamics.Dynamics.OnlineLearning.PeriodicScalar
lake build --wfail OptimizationDynamics.LowerBound.OnlineLearning.PeriodicPerturbation
lake build --wfail OptimizationDynamicsTest.PeriodicPerturbation
lake build --wfail OptimizationDynamics.Complexity.Precision.OrderedProx
lake build --wfail OptimizationDynamicsTest.OrderedProx
lake build --wfail OptimizationDynamics.Complexity.Precision.RationalOrderedProx
lake build --wfail OptimizationDynamicsTest.RationalOrderedProx
lake build --wfail OptimizationDynamics.LowerBound.OnlineLearning.FinitePerturbation
lake build --wfail OptimizationDynamicsTest.FinitePerturbation
lake build --wfail OptimizationDynamics.Dynamics.OnlineLearning.CDFTransfer
lake build --wfail OptimizationDynamicsTest.CDFTransfer
lake build --wfail OptimizationDynamics.Convergence.OnlineLearning.ScalarLogistic
lake build --wfail OptimizationDynamics.LowerBound.OnlineLearning.SharedPerturbation
lake build --wfail OptimizationDynamicsTest.SharedPerturbation
lake build --wfail OptimizationDynamics.LowerBound.OnlineLearning.PerturbationReuse
lake build --wfail OptimizationDynamicsTest.PerturbationReuse
lake build --wfail OptimizationDynamics.LowerBound.OnlineLearning.ScalarTracking
lake build --wfail OptimizationDynamicsTest.ScalarTracking
lake build --wfail OptimizationDynamics.Dynamics.OnlineLearning.ExpertComparisons
lake build --wfail OptimizationDynamicsTest.ExpertComparisons
```

The verifier uses the standard library only. It checks rational block KKT
conditions, mixed-precision rounding, monotonicity and error after repair,
and an optimality certificate for the worst-case fractional-bit envelope.
It does not trust a numerical PAVA implementation, recompute a sigmoid, or
claim that the generic JSON file is a compact wire encoding.

The certified objective is evaluated at **mathematical** sigmoids of the
rational encoded logits. Float64 probability outputs and their rounding
have a separate numerical error, not included in this certificate. Actual
rounding errors may be below the envelope, including zero on aligned inputs.

`codec.py` instead returns exact rational cumulative probabilities via
square-root-odds indices and probability PAVA. Its decoder requires shared
exact sites and regenerates the precision plan. The saved packet counts
header/digests, partition, every index/endpoint bit, and padding; source scores,
shared-site setup and the separate certificate are outside the protocol.
`verify_codec.py` imports neither planner, encoder, PAVA, nor transcendental
evaluation. It shares the strict binary parser and the structural KKT checker.
It also verifies the canonical precision tie order, which is necessary for
consistent decoding. The Python program is not formally verified.

The rational codec's conservative `16 sum D*4^-b` bound includes finite
probability output. It is not the earlier ideal-logit `sum D*4^-b/32` bound;
compare modes within their stated model. See [the full codec proof and
resource accounting](../../docs/research/rational_codec.md).

The benchmark includes standard SciPy PAVA and charges planning and rational
verification separately. The rational pipeline is slower than standard PAVA.
Comparisons with a generic constrained optimizer illustrate a mathematical
reduction, not an improvement to state-of-the-art isotonic regression.

See [the proofs and limitations](../../docs/research/ordered_prox.md),
[results registry](../../docs/research/RESULTS.md), and
[bibliography](../../docs/research/BIBLIOGRAPHY.md).

`learning.py` tests the application where only one action is required. It uses
a finite scalar perturbation, exact integer score comparisons, and a certified
reusable table. `verify_learning.py` independently checks complete input bytes,
all finite policy decisions through convex-hull crossings, realized actions,
int64 safety, exact expected regret, and the action transcript. It imports no
NumPy or actor code. `benchmark_learning.py` compares held-out inputs with
training-selected fine/coarse/hierarchical Hedge and FTL; all methods send the
same size action stream. Setup, training, feedback input and traced allocation
costs are retained. The full general-grid spectral/FTRL upper guarantee
still has a written proof; cycle 9 completes the actual two-action logistic
upper bound in Lean. See [the application note](../../docs/research/ordered_learning.md).

`finite_lower.py` constructs tail or central-atom oblivious adversaries for
fixed finite scalar-FPL laws. Its independent verifier replays the original
two-action score comparisons with exact rational losses. See [the universal
lower-bound proof and scope](../../docs/research/finite_perturbation_lower_bound.md).
Cycle 5 proves the complete finite weighted two-action theorem and exact
support-size corollaries in Lean. Its equal-charge warm-up is a different
valid witness from the Python constructor; neither the Python program nor the
full general-grid FTRL upper bound is thereby formally verified. See [formal proof
scope and prior-art limits](../../docs/research/formal_finite_perturbation.md).

`lazy_learning.py` evaluates the same finite law implicitly, either eagerly
or by reading bits until an entire prefix cell has a certified action. Both
methods avoid the literal exponential table. A separate mode rounds only
CDF comparison inputs, enclosing the induced error with the proved sigmoid
Lipschitz bound; cumulative losses and score comparisons remain exact.
`verify_lazy.py` checks all possible completions of each accepted prefix,
capped leaves, bit-reservoir accounting and the action packet without NumPy
or actor imports. It bounds policy expectation through exact hull crossings
and quantile counts without enumerating the implicit table. It validates
CDF-local quantile certificates. Cycle 7 strengthens this checker to
reconstruct the canonical logarithm midpoint and rounding at every executed
leaf. The entry generator and complete program are not formally verified.

The saved 11 inputs compare three modes at a 24-bit cap. Lazy sampling reads
fewer bits on every saved trajectory; runtime improves on sparse alternation
but worsens on dense quadratic geometry. Mean bits on one seeded trajectory
are distinct from the proved expected-depth bound and the worst-case cap.
All modes transmit the same size action packet. See [the sampling proof,
comparison costs and negative cases](../../docs/research/lazy_sampling.md).

`dyadic_math.py` uses directed integer rounding to control CDF denominator
growth while preserving the original canonical quantiles. The checker uses
exact reference series, without importing that recurrence. `lazy_learning.py`
also supports a cutoff that completes the same random word when early
stopping fails. The new benchmark retains the faster eager baseline, all
raw timing repetitions, two action seeds, horizons 64/256 and exact
geometry-dependent bit bounds. It also checks a counterexample where
correct rounding of the true logit changes the original finite policy.
See [arithmetic cost, boundary geometry and all measurements](../../docs/research/dyadic_sampling.md).

`mpfr_math.py` adds optional GMP/MPFR baselines while preserving the original
canonical finite policy. Directed numerical intervals carry independently
checked rational certificates; the checker needs only the standard library.
`benchmark_mpfr.py` separates warm execution, execution plus trace checking,
and complete fresh-process jobs, including native memory and common policy
audits. Use `--refresh-cold PATH` to repeat the latter without rerunning warm
timings. Its memory source is the current executable's `VmHWM`, since the
lifetime `rusage` high-water mark can inherit parent history.

The saved comparison contains five modes, sixteen cases and eighty traces.
MPFR often improves warm execution; smaller certificate degree does not
consistently improve the verified pipeline. Fresh perturbations are imposed
in that experiment; cycle 9 supplies the stronger one-time baseline.
The new Lean CDF-transfer module proves classical discrepancy/variation
and actual two-action regret bounds. See [external arithmetic and formal
scope](../../docs/research/external_arithmetic.md).

`shared_learning.py` draws and certifies one quantile, caches exact integer
score coefficients, and reuses the draw. `verify_shared.py` checks a separate
one-time header and all pathwise actions. The expected marginal regret is
unchanged on oblivious inputs, while total bits and repeated quantile work
fall. `benchmark_shared.py` retains three rotated complete-process runs per
method/case in addition to actor and verified-pipeline timing.

`adaptive_attack.py` constructs a bounded causal zero-loss-probe adversary.
Its standard-library verifier checks every shared atom and independently
enumerates the fresh-noise feedback tree, including branchwise comparators.
An oblivious alternating sequence also separates shared/fresh variance.
These are exact finite-outcome calculations, not Monte Carlo. The general
causal attack is proved on paper; the pathwise expectation, finite-law lower
bridge and logistic upper bound are Lean checked. See [proofs, measurements
and scope](../../docs/research/shared_randomness.md).

`reuse_attack.py` integrates a continuous uniform perturbation exactly on
announced reuse blocks. Its independent checker instead simulates every
integer-threshold cell, then convolves the joint state/loss distribution.
Five cases check the actual global comparator, the new pair/refresh lower
bound and the scalar comparison-capacity bound. The actual finite-law
two-round causal lemma and a sharp four-atom witness are now Lean checked;
arbitrary-law/history aggregation remains a paper proof. See
[the matching restricted frontier](../../docs/research/perturbation_refresh.md).

uniform_learning.py implements a separate uniform-midpoint FPL policy:
all quantiles, CDF counts and scores use integers. It supports eager,
one-time and first-pure-prefix sampling, plus direct binary count sampling.
The independent verifier integrates the implicit law to obtain exact
expected regret and exact expected prefix bits. It also checks whole-prefix
purity, minimal stopping depth, ties, int64 safety and all resource counters.

benchmark_uniform.py compares three logistic baselines and three uniform
variants on the original sixteen cases, then adds four binary cases with a
direct-count variant. Each method retains three rotated warm, verified and
complete fresh-process runs. Different policies receive different accuracy
audits; no byte-equivalence or accuracy claim follows from the uniform
policy being cheaper. See [proofs and measurements](../../docs/research/uniform_sampling.md).

causal_pep.py synthesizes optimal noise-cell laws for a finite-horizon
endpoint-loss game. It compares direct weights and cumulative masses;
verify_causal_pep.py independently checks exact primal/dual certificates,
all pure-noise payoffs and complete-job resource records. Solver success
and a smaller numerical tolerance are not proof certificates.

tracking_attack.py implements a law-independent causal predictor which
learns the scalar's integer-comparison cell after the first action change.
The independent checker reconstructs its knowledge from all lower/upper
observations. Lean checks the actual path regret bounds T/2-2 and the
fair-initial-bit bound T/2-3/2 for every real scalar. The conditional
multi-block consequence remains a paper proof. See [the theorem, game
reduction and resource accounting](../../docs/research/causal_pep.md).

expert_tracking.py extends comparison learning to an explicit finite expert
set with an arbitrary fixed private offset vector. Its public predictor
receives no offsets: it descends learned pair comparisons, and each later
mistake identifies a new integer comparison cut. The independent checker
uses graph reachability and counterfactual endpoint tests. The general
binom(n,2)+first-error bound has a complete written proof and exact execution
checks, but is not Lean formalized. See [the proof and endpoint reduction](../../docs/research/expert_tracking.md).

periodic_pep.py constructs a near-minimax interval from four public periodic
adversaries and a geometric noise law, with no LP solve. It exports the same
finite-game format for the unchanged generic verifier. The all-horizon paper
proof identifies even/odd gap limits 5/6 and 2/3 with an exponentially small
remainder. The resource comparison requests an interval width in advance;
its LP baselines usually provide the stronger exact value. Generic LP-size
fields describe the interoperable formulation, not an allocated matrix.
See [the parity proof and resource scope](../../docs/research/periodic_pep.md).

ExpertComparisons.lean now proves the lexicographic unit-window step and
the permanent cut for all future integer cost vectors, including ties.
The general graph-descent controller/mistake bound remains a written proof.

PeriodicScalar.lean executes the public periodic controller using a relative
four-round clock and two known setup rounds after a wrong first prediction.
PeriodicPerturbation.lean proves its actual-path lower bound T/2-C_p for
every real scalar and positive constant rate, including ties, reflection,
terminal overshoots and finite weighted laws. The new finite-law geometric
upper is also Lean checked below; measure-level minimax and parity limits
still have written proofs. No separate sampling/history model is added.

ExportPeriodic.lean emits exact trajectories; verify_periodic_trace.py
reconstructs the absolute-clock policy from public observations, using only
the standard library. The saved 3,072 executions cover 188,608 decisions
through horizon 128. Eighty geometric-law profiles also check the history
information budget exactly. This is execution evidence, with no new timing
measurement or claim that the Python program is fully formalized. The Lean
evaluator materializes a trace; the streaming controller's state bound does
not include that list. See [formal scope and entropy distinctions](../../docs/research/periodic_pep.md).

geometric_pep.py uses a newly derived three-round recurrence for the geometric
law's exact worst-case value. Its compact interval stores a rational center
and a symbolic dyadic correction, with no public-state graph, flow or explicit
weight table. verify_geometric_pep.py checks integer specialization and width
contracts using the fixed verified theorems. Exact expansion is a separate
operation capped at a 4,096-bit dyadic exponent; large inputs remain symbolic.
The saved 67 certificates include horizon 10^100. These are minimax intervals,
not new exact minimax values.

geometric_response.py implements the public remaining-horizon best response
to that law. Its checker instead uses all public comparison bounds and an
independent maximum recurrence, validating 1,536 executions and 94,304
decisions. General attainment has a written proof; the finite-law upper
against every public tree is Lean checked, including the actual comparator.

benchmark_geometric_pep.py compares identical intervals with the unchanged
graph-based constructor at horizons 16,24,32. It separately records a cached
proof build check and three actual kernel replays. Per-certificate jobs reuse
that fixed theory; clean compilation/dependency installation is not timed.
Sampled setup memory belongs to the live checker child, located through PPid
relations. A small certificate alone does not establish a cold end-to-end
resource improvement. See [the proof and representation contract](../../docs/research/geometric_pep.md)
and [validation](../../docs/research/VALIDATION_CYCLE14.md).

dyadic_pep.py returns ordinary dyadic endpoints at the minimum common grid
precision enclosing both analytic bounds. A complete written residue/parity
proof selects k or k+1 fractional bits for width 2^-k. Generic containment,
minimum-grid and sparse-comparison lemmas are Lean checked; the specialized
selection program is independently audited. All 992 saved certificates through
10^1000 pass, including the three exceptional zero-bit horizons.
benchmark_dyadic_pep.py compares byte-identical ordinary outputs with full
exact expansion followed by rounding. At one billion rounds and k=64, the
median complete query takes 0.073432 versus 1.929427 seconds and sampled
VmHWM is 13.2 versus 235.4 MB. Direct rounding loses at the two smaller measured
horizons; both methods reuse theorem setup, and neither computes the exact
minimax value. See [the precision theorem and contract](../../docs/research/dyadic_pep.md).
