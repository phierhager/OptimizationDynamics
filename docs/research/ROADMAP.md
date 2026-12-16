# Optimization frontier research roadmap

Updated 16 December 2026, cycle 15. Goal remains active. Research branch
`codex/resource-frontier` is based on `af0bc3856c05606cb076cdc7c18a76c3d499ef2d`
in `/workspace/OptimizationDynamics-frontier`. This is a sequence of research
checkpoints, not completion of M1–M7.

## Milestone status

| Milestone | Current evidence | Remaining gap |
| --- | --- | --- |
| M1 — Understand | Selected OpenAI ATG/Euclidean-geometry interfaces and proofs read; source bytes pinned. Theorem 6.1's placement geometry and compactness construction now reconstructed. Cumulative paired entropy, isotonic regression, FPL and interval-sampling ingredients identified | Ulam/Scholze primary texts unread; ACU/OpenAI external formal archives not replayed; a general finite price oracle and broader continuous-dimension/Gaussian-filtration reconstruction remain needed |
| M2 — Connect | Collinear rank-one ATG gives a cumulative-entropy prox; fixed dynamics give exact robust precision budgets. Uniform smoothing has a separate classical Gini/CRPS conjugate | No reduction from a general optimizer to an arithmetic placed-tensor transformation; no justified absolute-shtuka optimization transport |
| M3 — Discover | Candidate precision/certificate separations, finite-law and causal-pair lower bounds, finite-error expert tracking, parity limits, an exact geometric-law recurrence and a minimum dyadic-precision rule | External priority unresolved. The fixed-law value is not the exact minimax value. Minimax integration/limits, general expert paths, conditional histories and the full resource frontier are not fully Lean formalized |
| M4 — Construct | Certified precision allocators/codecs, implicit exact learners, graph-based near-minimax PEP intervals, a compact symbolic constructor and minimum-grid ordinary output without exact expansion | Published sampler/application baselines and broader algorithm families remain needed. The compact checker reuses fixed verified theorems; setup and expansion costs are separate resources |
| M5 — Verify | The periodic lower bound is Lean checked for all real scalars and positive rates. The closed finite-geometric upper covers every public tree and its actual comparator. Generic dyadic containment, minimum precision and sparse clearing are Lean checked | Specialized dyadic selection, measure-level minimax/limits, general geometric attainment, expert graph descent/count, spectral/PAVA, general-grid smoothing and conditional histories remain written mathematics; Python programs are not fully formalized |
| M6 — Validate | Exact minimax points reach 32; graph intervals 64; symbolic certificates 10^100. All 18 new matched jobs certify identical intervals. At T=32 reused-theory queries take 0.058781 versus 1.191831 seconds, with lower sampled worker memory and proof bytes | Cached build/kernel setup adds 30.269070 seconds and replay peaks reach 3.78 GB. First-use time and cold total memory worsen. Prior LP comparisons have stronger exact outputs. No general SOTA, industrial, energy or statistically robust hardware claim |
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
- **Cycle 14:** the geometric law's exact written value has a three-round
  halving remainder. Its operational finite-law upper guarantee and closed
  form are Lean checked for every public tree. The [symbolic constructor](geometric_pep.md)
  validates 67 certificates through T=10^100 without expanding huge powers.
  An attaining public controller has 1,536 independently checked executions.
  General attainment and the expanded-rational representation lower bound
  remain written proofs. Eighteen matched jobs show faster/smaller queries
  when fixed theory is reused, while first-use setup and cold memory cost
  more. Both ledgers are in [cycle 14 validation](VALIDATION_CYCLE14.md).
- **Cycle 15:** a complete [minimum-precision proof](dyadic_pep.md) separates
  ordinary approximate endpoints from exact-rational expansion. Every feasible
  width 2^-k request needs k or k+1 fractional grid bits, with explicit parity
  and terminal exceptions. Generic enclosure/minimality and sparse clearing
  are Lean checked; the specialized selection program is independently audited.
  All 992 certificates through 10^1000 and 24 matched resource jobs pass.
  At T=10^9,k=64 direct rounding takes 0.073432 versus 1.929427 seconds and
  sampled RSS falls from 235.4 to 13.2 MB. It loses at the two smaller horizons;
  both methods exclude reused theorem setup. This advances one stated output
  contract rather than the unknown exact minimax value or unrestricted PEP.
  Renewed primary-source requests and connected-file searches retrieved no
  new primary paper, so the novelty audit remains open.
  A further primary EG reading reconstructs the placement seminorm and
  transport bound, with an elementary centered-error consequence. Its
  compactness construction leaves the finite value/subgradient oracle to
  be supplied before algorithmic use; see [the precise interface](spectral_price_oracles.md).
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
| 2 | Strengthen the causal PEP and comparison learning | Extend the now-verified finite-geometric upper to measure-level minimax/limits and formal general attainment. Compare minimum-grid certificates with other sparse arithmetic and richer optimization certificates. Keep latent and observable entropy distinct. Exact minimax values still need richer policies/laws. Improve expert n-dependence and graph descent/count; add support, expected-bit and memory constraints |
| 3 | Broaden accuracy–resource comparisons | Sweep rates, support caps, confidence contracts, independent workloads and real application data against established learners and published Han–Hoshi, librvg and randomness-recycling implementations. Charge setup, numerical and verification work; retain worse cases |
| 4 | Exploit arithmetic only where it preserves the chosen policy/guarantee | Test effective binary uniform caps, exact implicit logistic CDF counts, and posterior/randomness recycling. Distinguish fewer requested bits from less arithmetic, memory and complete-job time |
| 5 | Quantify confidence/feedback frontiers and more general refresh policies | Compare the classical entropy baseline, probe attack and structural reuse bound. Secret/adaptive refresh, rate changes and retained-source rescaling require separate analysis; abandon overbroad reuse claims |
| 6 | Scale certified precision allocation and general-grid geometry | Try structured or SDP certificates on nonorthogonal channels and prove the relevant spectral/energy composition. Require a stronger certificate or reproducible advantage, rather than extra formalization volume |
| 7 | Reconstruct Ulam/ACU/Scholze primary sources and prove a concrete arithmetic reduction | Pin bytes/declarations, audit axioms and distinguish existence from conditional calculus. For EG placement optimization, supply a finite certified value/subgradient oracle and charge its cost. Prove local-map, branching, approximation, denominator and modulus hypotheses before transferring a tensor lower bound; reject the connection if those hypotheses fail |

## Ownership and integration

Contributions are organized by subject: precision in Complexity/Precision
and LowerBound/Precision; ordered geometry in Geometry/OrderedSimplex and
Geometry/Simplex; scalar learners and obstructions in Dynamics/OnlineLearning,
Convergence/OnlineLearning and LowerBound/OnlineLearning. Executables are in
research/precision and research/ordered_prox; research records are in
docs/research. Modules remain independently importable.

The parallel codex/p0-p1-p2-formalization branch was fetched read-only at
8632900dd1188becf53f03adc8fefbcdd278400c. The new DyadicBracket module has
no peer counterpart. Across the whole research branch, formal changed
paths overlap only in generated All and the taxonomy vocabulary (one FPL
entry from cycle 9). Cycle 14 extracted common comparator algebra in
the research-owned SharedPerturbation and PeriodicScalar modules, which have
no peer counterpart. Cycle 15 adds one independently importable precision
module and its tests, with no new shared mathematical-source edit. Existing
mathematical signatures and the peer's branch are preserved. Generated
citation/name/result indexes must be rebuilt from the
combined export, preserving both branches. The disposable pinned integration
checks are recorded in [cycle 10](VALIDATION_CYCLE10.md) and
[cycle 11](VALIDATION_CYCLE11.md), [cycle 12](VALIDATION_CYCLE12.md) and
[cycle 13](VALIDATION_CYCLE13.md), [cycle 14](VALIDATION_CYCLE14.md) and
[cycle 15 validation](VALIDATION_CYCLE15.md).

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
scope. The [cycle 14 checkpoint](VALIDATION_CYCLE14.md) covers the geometric
recurrence, verified finite-law upper, symbolic representation and cost ledger.
The [cycle 15 checkpoint](VALIDATION_CYCLE15.md) covers the minimum ordinary
precision rule, sparse rounding, matched measured outputs and pinned compatibility.
Measure-level limits and primary-source priority work remain open.
