# Optimization frontier research roadmap

Updated 16 December 2026, cycle 13. Goal remains active. Research branch
`codex/resource-frontier` is based on `af0bc3856c05606cb076cdc7c18a76c3d499ef2d`
in `/workspace/OptimizationDynamics-frontier`. This is a sequence of research
checkpoints, not completion of M1–M7.

## Milestone status

| Milestone | Current evidence | Remaining gap |
| --- | --- | --- |
| M1 — Understand | Selected OpenAI ATG/Euclidean-geometry interfaces and proofs read; source bytes pinned. Cumulative paired entropy, isotonic regression, FPL and interval-sampling ingredients identified | Ulam/Scholze primary texts unread; ACU/OpenAI external formal archives not replayed; broader spectral/continuous-dimension/Gaussian-filtration reconstruction incomplete |
| M2 — Connect | Collinear rank-one ATG gives a cumulative-entropy prox; fixed dynamics give exact robust precision budgets. Uniform smoothing has a separate classical Gini/CRPS conjugate | No reduction from a general optimizer to an arithmetic placed-tensor transformation; no justified absolute-shtuka optimization transport |
| M3 — Discover | Candidate precision/certificate separations, finite-law and causal-pair lower bounds, finite-error expert tracking, and a written proof resolving the scalar parity limits with an exponential remainder | External priority unresolved. Strong parity limits, general expert paths, conditional block/history composition and the full three-parameter frontier are not fully Lean formalized |
| M4 — Construct | Certified precision allocators/codecs, implicit exact learners and an explicit near-minimax PEP constructor avoiding an LP solve | Published sampler/application baselines and broader algorithm families still needed; classical sampling, Bellman and order components are not claimed as new algorithms |
| M5 — Verify | The periodic controller's complete actual-path T/2-C_p lower bound is Lean checked for all real scalars and positive rates, including finite-law averaging. Expert unit-window/permanent-cut and earlier precision/logistic bounds are formal | Geometric upper bound, measure-level minimax/limits, expert graph descent/count, spectral/PAVA bridge, general-grid smoothing and conditional-history composition remain written mathematics; Python programs are not fully formalized |
| M6 — Validate | Exact minimax points reach horizon 32; explicit near-minimax intervals reach 64. All 27 new fixed-width comparison jobs certify; at T=32 construction is 7.34 times faster than the faster LP and uses less measured memory than both. General expert audit covers 225,600 decisions | LPs return stronger exact values; the new certificate uses larger denominators. No general SOTA, industrial, energy or statistically robust hardware claim; improvements depend on the stated accuracy contract |
| M7 — Unify | Candidate announced-block scalar frontier has order sqrt(T)+T/M+(T-m); separate computation, bit, proof-size and native-memory ledgers | No unified five-resource Pareto frontier, no unrestricted oracle lower bound, no general tensor-to-optimization theorem |

## Evidence to preserve

- **Precision:** exact integer certificates and ten small certified frontiers;
  a family where scalarization doubles the required bits, and a Lean-checked
  gap for every finite linear-direction certificate. Squared-error structure
  closes that gap. Novelty is pending, and general box checking is NP-hard.
- **Spectral geometry:** the collinear entropy/PAVA bridge and spatial-energy
  FTRL proof are written. A sharp l1-conditioning obstruction rules out an
  unqualified dimension-independent acceleration claim. Rational codec
  packets include headers, partitions and endpoint bits; dense-case bit
  savings do not imply a faster decoder.
- **Finite randomness:** the complete finite-law lower bound T/[4(M+2)] is
  Lean checked. Implicit quantiles avoid an exponential table. Certified
  dyadic/GMP/MPFR kernels retain the canonical policy, and a true-log rounding
  counterexample prevents replacing its finite coordinates silently.
- **Feedback and confidence:** one-time FPL saves work on oblivious expected
  regret, while a causal probe attack and an exact variance calculation
  separate adaptive/confidence guarantees. The new pair PEP gives sharp
  learner loss 1+1/min(M,4) against eight causal endpoint strategies; finite
  lower/sharpness statements are Lean checked. Global aggregation is paper. Its sharp learner-loss law is not
  regret-optimal; an exact two-round counterexample is retained.
- **Cycle 11:** a law-independent lattice tracker gives actual regret
  at least T/2-2 pathwise, and T/2-3/2 after one fair adversary bit, in Lean.
  Classical FTL upper counting fixes the held-scalar minimax coefficient
  at 1/2. A finite-horizon PEP has exact primal/dual certificates and a
  cubic sparse formulation. Numerical tolerance can reverse which basis
  certifies; retain all rejections. See [theory](causal_pep.md) and
  [validation](VALIDATION_CYCLE11.md).
- **Cycle 12:** periodic probing and a geometric-tail potential prove the
  even/odd gap limits 5/6 and 2/3, with error at most
  2^-max(0,floor((T-2)/3)). The complete [written proof](periodic_pep.md)
  includes every terminal case and a rejected earlier policy mixture.
  The explicit constructor produces independently checked near-minimax
  intervals through horizon 64. Its resource comparison uses a predeclared
  interval-width contract; exact LP values are a stronger output.
- **Cycle 13:** the complete periodic lower bound is proved from an executed
  public controller in Lean. An independent absolute-clock audit checks
  3,072 exported executions and 188,608 decisions. The geometric upper
  budget is interpreted by the classical Shannon chain rule and checked
  on 80 exact information profiles. A one-round counterexample prevents
  transferring private-seed entropy merely from comparison equivalence;
  information content is not a measured communication reduction.
- **Finite expert sets:** a law-blind comparison-learning controller makes
  at most binom(n,2)+first-error mistakes against any fixed real offset
  vector. The resulting minimax gap is O(n^2), independent of T. This has
  a complete [written proof](expert_tracking.md) and independent exact
  execution checks; the local lexicographic pair cut is now Lean checked,
  while the general controller theorem is not. The
  scalar endpoint reduction also applies to the sampled rank-one learner
  on any ordered grid under linear unit-Lipschitz losses.
- **Measured tradeoffs:** uniform has lower expected regret on 13/16 original
  cases, but loses three originals and all four binary additions. Against
  one-time logistic it improves both regret and complete-job time on 12/16;
  warm verified pipelines usually lose. Uniform prefix sampling saves bits
  but loses all sixteen warm actor comparisons to eager integer sampling.
  Keep these negative results and all complete-job costs.

See the [results registry](RESULTS.md), [bibliography](BIBLIOGRAPHY.md) and
[source manifest](sources.json) for established results, candidate discoveries,
conjectures, failures and exact source-reading scope. Benchmarks do not
promote conjectures or settle priority.

## Next falsifiable investigations

| Priority | Investigation | Success or rejection criterion |
| --- | --- | --- |
| 1 | Audit novelty against primary adaptive-FPL, limited-randomness, precision-allocation and interval-sampling literature | Locate precise matching statements; reclassify known results and retain exact locators. Metadata and code searches alone do not establish priority |
| 2 | Strengthen and formalize the causal PEP and comparison learning | Complete the geometric upper bound and measure-level parity sandwich using existing probability/history APIs; the operational lower bound is now Lean checked. Test an analytic interval certificate that avoids the public-state graph, charging proof checking. Keep infinite/capped latent entropy distinct. Exact finite values need richer policies: reweighting the four fixed periodic policies is insufficient at T=8. Improve expert n-dependence and graph descent/count. Extend PEP to support, expected-bit and memory constraints |
| 3 | Broaden accuracy–resource comparisons | Sweep rates, support caps, confidence contracts, independent workloads and real application data against established learners and published Han–Hoshi, librvg and randomness-recycling implementations. Charge setup, numerical and verification work; retain worse cases |
| 4 | Exploit arithmetic only where it preserves the chosen policy/guarantee | Test effective binary uniform caps, exact implicit logistic CDF counts, and posterior/randomness recycling. Distinguish fewer requested bits from less arithmetic, memory and complete-job time |
| 5 | Quantify confidence/feedback frontiers and more general refresh policies | Compare the classical entropy baseline, probe attack and structural reuse bound. Secret/adaptive refresh, rate changes and retained-source rescaling require separate analysis; abandon overbroad reuse claims |
| 6 | Scale certified precision allocation and general-grid geometry | Try structured or SDP certificates on nonorthogonal channels and prove the relevant spectral/energy composition. Require a stronger certificate or reproducible advantage, rather than extra formalization volume |
| 7 | Reconstruct Ulam/ACU/Scholze primary sources and prove a concrete arithmetic reduction | Pin bytes/declarations, audit axioms and distinguish existence from conditional calculus. Prove local-map, branching, approximation, denominator and modulus hypotheses before transferring a tensor lower bound; reject the connection if those hypotheses fail |

## Ownership and integration

Contributions are organized by subject: precision in Complexity/Precision
and LowerBound/Precision; ordered geometry in Geometry/OrderedSimplex and
Geometry/Simplex; scalar learners and obstructions in Dynamics/OnlineLearning,
Convergence/OnlineLearning and LowerBound/OnlineLearning. Executables are in
research/precision and research/ordered_prox; research records are in
docs/research. Modules remain independently importable.

The parallel codex/p0-p1-p2-formalization branch was fetched read-only at
6144c2c3684f071e3b012d4b2fa2b448ace25129. No new online-learning module or
declaration overlaps it. Across the whole research branch, formal changed
paths overlap only in generated All and the taxonomy vocabulary (one FPL
entry from cycle 9). This cycle changes only generated All among existing
formal files. Existing mathematical signatures and the peer's ref are not
modified. Generated citation/name/result indexes must be rebuilt from the
combined export, preserving both branches. The disposable pinned integration
checks are recorded in [cycle 10](VALIDATION_CYCLE10.md) and
[cycle 11](VALIDATION_CYCLE11.md), [cycle 12](VALIDATION_CYCLE12.md) and
[cycle 13 validation](VALIDATION_CYCLE13.md).

No push, merge into the peer branch or publication is part of these local
checkpoints. Validation and ownership history remain in the detailed records:
[1](VALIDATION.md), [2](VALIDATION_CYCLE2.md), [3](VALIDATION_CYCLE3.md),
[4](VALIDATION_CYCLE4.md), [5](VALIDATION_CYCLE5.md), [6](VALIDATION_CYCLE6.md),
[7](VALIDATION_CYCLE7.md), [8](VALIDATION_CYCLE8.md), [9](VALIDATION_CYCLE9.md),
[10](VALIDATION_CYCLE10.md).

The [cycle 11 checkpoint](VALIDATION_CYCLE11.md) covers the tracking theorem,
finite-horizon certificates, solver-basis resources and pinned compatibility.
The [cycle 12 checkpoint](VALIDATION_CYCLE12.md) covers the parity proof,
explicit interval constructor, resource comparison and local expert cut.
The [cycle 13 checkpoint](VALIDATION_CYCLE13.md) covers the complete periodic
lower formalization, independent execution traces and information-budget
scope. Upper/limit formalization and primary-source priority work remain open.
