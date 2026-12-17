# Research results registry

17 December 2026. **Proved** describes mathematical validity; **candidate**
describes novelty status. The distinction is intentional.

| ID | Classification | Statement and evidence | Limits |
| --- | --- | --- | --- |
| P-01 | Established tool, implemented and Lean checked | Directional support constraints and a separable integer Lagrange lower bound for robust precision budgets. `RobustError.lean`, `Certificates.lean`; independent rational verifier | Weak duality and one-dimensional discrete minimization are standard; no novelty claim |
| P-02 | Locally derived candidate, proved and Lean checked | For transient `(1-2⁻²ᵏ,0)` and orthogonal uncertainty `(0,±2⁻ᵇ)`, exact error ≤1 needs `b=k`; the triangle bound needs `b=2k`. `scalarization_precision_gap` | Prior-art audit pending; a limitation of scalar certificates for a fixed update, not an unrestricted optimization lower bound |
| P-03 | Research algorithm, exact small-instance results | Directional dual discovery followed by rational rechecking and optional integer search. Ten saved instances have feasible schedules and matching global integer lower bounds | Offline known-generator model; exact norm checking enumerates `2^n` signs; discovery need not succeed on other instances |
| P-04 | Measured model improvement | Six-step alternating-channel quadratic dynamics: 19 weighted bits versus 30 for optimally tuned uniform bits and 24 under the triangle bound; direct rational trajectories checked | 36.7% and 20.8% abstract bit reductions, respectively; no measured hardware speedup or SOTA claim |
| P-05 | Measured model improvement from computable inputs | Initial-gradient/strong-convexity data give a transient bound and noise budget `39/1024`; the allocator uses 26 bits versus uniform 36 and triangle 29, and guarantees final distance ≤`3/4` | Scheduler does not use the solution; optimality is for the prescribed noise budget. Generator construction and initial information are held fixed, not included in variable-bit totals |
| P-06 | Locally derived candidate: relaxation obstruction and stronger certificate | Two orthogonal channels at tolerance `27/25` need two bits, but every finite linear-direction certificate has value ≤1. A squared-error certificate gives `2084/1875`, whose ceiling proves the optimum. Lean proof and exact regression test | Does not establish novelty in robust/integer optimization. The stronger separable certificate requires orthogonality; generic certificates remain incomplete |
| C-01 | Established obstruction, reconstructed | Exact robust box-error evaluation contains MAX-CUT through a graph incidence matrix: worst squared norm equals four times the maximum cut | General evaluation is NP-hard; decision that a bound holds is a coNP-hard universal question. Elementary reduction, not a new complexity theorem |
| T-01 | Established source result, read, not independently replayed | Compatible Euclidean tensor prices charge shared indices by normalized mean width; arithmetic two-error stability constrains dyadic network approximations | Requires the precise placed-tensor and arithmetic models; external formal scope is narrower than all paper statements |
| T-02 | Conditional derived corollary | A network cost/branch/precision/error exclusion inequality follows from ATG Theorem 1.1; derivation in `tensor_geometry.md` | A rearrangement of the source theorem; no optimization reduction or new tensor theorem |
| T-03 | Established primary geometry reconstructed; elementary consequence | EG Theorem 6.1 and (6.1) give a convex, congruence-invariant placement seminorm and weighted transport stability. Translation invariance sharpens the error bound to the infimum over a common error shift; see [oracle requirements](spectral_price_oracles.md) | No novelty claim. The compactness construction supplies no certified finite value/subgradient oracle. Its computation and precision costs must be established before an algorithmic optimization comparison |
| S-01 | Research lead, unverified primary source | Filtered rank heights, subgradients, and entropy allowance may supply structured certificates for selection/resource allocation | Ulam PDF inaccessible, ACU source not audited, no arithmetic existence claim |
| O-01 | Derived mathematical bridge, proof on paper and independent numerical checks | ATG B.1 in collinear rank one equals the conjugate of negative cumulative paired Shannon entropy. A classical PAVA solves its prox in linear arithmetic work. See `ordered_prox.md` | Entropy and PAVA are established; full bridge is not yet a Lean theorem and no priority claim is established |
| O-02 | Candidate precision composition, analytic components Lean checked | Exact pooling, dyadic logit rounding, and order repair give objective gap ≤`Σ D_B 4⁻ᵇᴮ/32`; a rational verifier checks actual repair and optimal unit-cost bits for this envelope | Final sigmoid/output rounding, metadata, integer/sign bits, and actual-error-optimal digit choices are excluded |
| O-03 | Measured model improvement | Eight ordered-prox instances pass exact structural/precision verification. At 1,024 dense sites: 7,238 versus 10,230 fractional bits for the same `2⁻²⁴` envelope, about 29.25% less | Rational pooling/certification is slower than standard SciPy PAVA. Generic-optimizer comparisons are not state-of-the-art PAVA speedups |
| O-04 | Locally derived sharp geometry, paper proof | Best `l1` strong-convexity constant is `(Σ 1/d_i)⁻¹`, hence `S/(n-1)²` on a uniform grid. An explicit Hessian construction approaches equality | Lean formalization and full prior-art audit pending; refutes an unqualified dimension-independent `l1` acceleration claim |
| O-05 | Standard FTRL specialization and precision consequence, paper proof | Spatial loss energy gives regret ≤`S ln(2)/η + η Σ E(g_t)/8`; repaired uniform `b`-bit logits add at most `LS T 2⁻ᵇ/8` for `L`-Lipschitz losses | Full-information model; online implementation and complete formal proof pending. `sqrt(T)` minimax order is classical, not newly discovered |

## Finite rational output and resource accounting

See [the full codec proof, format, and measurements](rational_codec.md).

| ID | Status | Statement / evidence | Scope / limitation |
| --- | --- | --- | --- |
| Q-01 | Locally derived analytic bound, Lean checked | Square-root-odds coding with radius `9/(16*2^b)` gives Bernoulli KL at most `16*4^-b`, including endpoint outputs and unbounded logits | Conservative constant; standard KL/companding ingredients; priority not audited |
| Q-02 | Written composition proof and exact instance verification; conditional Lean theorem | Weighted probability PAVA contracts KL toward ordered truth, giving actual rational-output gap `16 sum D*4^-b` | Lean takes contraction explicitly; full spectral identification, PAVA proof, Taylor routine, and Python decoder are not fully formalized |
| Q-03 | Standard covering argument, written proof | One-cut fixed codebooks need `0.5 log2(S/epsilon)-O(1)` bits, matching the finite grid's precision exponent | Classical Pinsker/covering reasoning, not a new lower-bound technique; no unrestricted multi-block or wire lower bound |
| Q-04 | Reproducible complete-packet improvement in a specified protocol | At 1,024 dense sites: 14,536 versus 17,000 bits, including header/digests, partition, all index/endpoint bits and padding; 16 certificates pass on eight inputs | Shared exact sites, source scores at encoder; setup, proof transport and application framing are additional costs. Sparse gains mostly disappear after overhead |
| Q-05 | Standard water-filling specialization, written proof and measurements | Same canonical plan as per-bit greedy using `O(B log B)` heap/comparison operations and fewer than `4B/3` removals. Recorded dense decoder about 0.030 s versus 0.155 s with the per-bit heap | Rational bit complexity remains; local three-run medians. Uniform decoder is still faster at about 0.016 s; no state-of-the-art runtime claim |

## Scalar-perturbation learning

See [the policy proof, application contract, and full comparison](ordered_learning.md).

| ID | Status | Statement / evidence | Scope / limitation |
| --- | --- | --- | --- |
| L-01 | Locally derived spectral-policy composition, written proof | A common logistic scalar selects the exact CPE-FTRL policy. Replacing its law by CDF discrepancy `D` adds at most `D sum_t V(g_t)` regret | Standard FPL/FTRL and variation/discrepancy ingredients; priority pending; no new Lean proof this cycle |
| L-02 | Standard lower-bound argument plus certified construction | Any fixed law from `b` fair bits has discrepancy at least `1/(2*2^b)`. Rational tables certify at most `129/(256*2^b)`, within 0.78125% | A frontier for score-independent scalar-law approximation, not unrestricted online randomness complexity; mathematical proof is written, interval checks are exact instances |
| L-03 | Application implementation and independent exact replay | Integer action selection and a different convex-hull verifier agree on all 15 held-out trajectories; expected regret sums over all 64 random states each round | Synthetic oblivious 1-Lipschitz full-information inputs, not an industrial workload. Python code is not formally verified |
| L-04 | Scoped measured runtime/accuracy tradeoff | On the 256-action nonconvex case, expected regret 2.3633 versus fine Hedge 5.6996, and warm online time about 2.17 ms versus 5.46 ms. Hierarchical Hedge regret is 2.9071 | Cold scalar setup about 21.6 ms, first job including training about 301 ms versus fine Hedge 29 ms. Regret gains are inconsistent elsewhere; FTL is stronger on benign cases but fails on reversed alternation |
| L-05 | Candidate original lower bound, complete two-action Lean proof and exact adversarial replay | Every constant-rate scalar-FPL learner with a fixed law indexed by `M` labels has an oblivious bounded loss sequence with expected regret at least `T/[4(M+2)]`, for `T` divisible by four. The formal proof checks the full witness and comparator | External priority remains open. Cycle 9 adds the two-action logistic upper interface and shared-path bridge; the quantile construction is not Lean formalized. Warm-up loss precision and the restricted class matter; see [formal proof scope](formal_finite_perturbation.md) |
| L-06 | Lean-checked representational consequence | A uniform average-regret target `ε>0` in that model requires `M≥1/(4ε)-2`; fixed `b`-bit tables satisfy the corresponding `2^b` lower bound | A fixed-law support constraint, not a lower bound on expected random bits for arbitrary sampling algorithms |
| L-07 | Classical interval-sampling specialization with a written certified composition | An implicit `2^B`-atom law can stop on pure probability prefixes and preserve exactly the eager actor's policy. With `s` active score-envelope lines, `E N≤min(B,ceil(log2(3(s-1)))+2)` | Program equality has a written argument and exhaustive small-word checks, not a full Lean proof. Fixed-law support is unchanged; neither implicit evaluation nor interval sampling is claimed as new |
| L-08 | Certified adaptive comparison precision, implemented and independently checked | Round a depth-`m` CDF query input at precision `m+6`, widen by the sigmoid `1/4` Lipschitz bound, and require total CDF width `2^-m/64`. Exact scores are preserved | Reuses the earlier Lean scalar inequality, but Taylor/actor/stopping programs are not formalized. Four guard bits can leave no series-error budget. Priority pending |
| L-09 | Scoped measured resource tradeoff | Eleven inputs, 33 traces and 2,112 decisions independently checked at cap 24. Observed mean requested bits fall from 24 to 1.55–8.67. At 256 alternating actions: 67.65 to 12.99 ms; at 256 quadratic actions: 55.10 to 134.70 ms | Three-run local medians with certificate construction; one seeded trajectory per input. Same-law expected regret, equal action-wire size, larger lazy traced allocations; no superiority over established samplers |
| L-10 | Standard numerical ingredients with a written certified composition | Directed dyadic Taylor/squaring gives CDF width `κ x^N/[4(N+1)!]+[κ(N+1)+2]2^-w` and bounded-size integer operands. Same canonical quantiles; independent exact-series containment and leaf reconstruction | Not a new rounding principle; paper proof, no full Lean program proof. Exponential/log kernels and supported ranges are explicit; see `dyadic_sampling.md` |
| L-11 | Locally derived complexity refinement, written proof and exact geometry audit | If `s-1` CDF boundaries fit in span `D≤min(1,(last_crossing-first_crossing)/4)`, failure probability at depth `m` is at most `min(1,3(s-1)2^-m,D+3*2^-m)`. Thus expected bits ≤`min(B,BD+4,ceil(log2(3(s-1)))+2)` | Strengthens this framework's support-only upper bound. Classical covering/interval-sampling ingredients; external priority and comparison with entropy bounds pending. Offline hull auditing is separately charged |
| L-12 | Derived representation obstruction, paper proof and exact regressions | For dyadic `x=m/2^p` with odd `m`, exact Taylor/squaring CDF lower endpoints have denominator bit length ≥`2^s(pN+v₂(N!))+1` | Elementary valuation reasoning for this rational kernel, not an unrestricted computational or tensor lower bound |
| L-13 | Measured computation improvement with preserved finite semantics | Across 16 cases, dyadic eager is 1.97–4.31× faster than rational eager (median 3.36×). All eager action packets agree byte for byte; 64 traces/7,168 decisions are independently audited | Traced allocation increases; same expected policy quality, bits and wire size. Full lazy beats optimized eager on only five cases. No external-sampler, hardware-energy or industrial claim |
| L-14 | Established discrepancy tool, Lean checked | Equal-mass action vectors with CDF discrepancy `D` differ in expected loss by at most `D*spatialVariation(g)`. The finite-time theorem allows varying `D_t`; the actual recursive two-action model has regret difference ≤`D sum abs(d_t)` | Reuses Mathlib summation by parts; no new minimax order. The spectral upper theorem, numerical kernels and adaptive-history models remain outside this formalization |
| L-15 | External numerical baseline, measured | On sixteen unchanged cases, GMP/MPFR preserve all canonical eager action bytes. MPFR eager beats dyadic eager on 14/16 warm executions, median 1.324×; it wins only 9/16 complete fresh jobs | Five modes, 80 traces/8,960 decisions. Numerical kernels inside one learner, not published external samplers. Cold jobs have one observation; native process memory is higher with MPFR |
| L-16 | Measured producer/verifier tradeoff | Under the fresh-sampling contract, MPFR lazy beats MPFR eager on 13/16 actor-plus-trace-checking pipelines, median speed ratio 2.818; it wins 12 complete cold jobs | Three-run pipeline medians; complete jobs include imports, common policy/resource audits and proof serialization. Cycle 9 adds the shared-draw baseline; broader published-sampler and workload comparisons remain open |
| L-17 | Envelope-optimal certificate degree, independently checked | Select the least positive `N` with `κ x^N/[4(N+1)!]≤2^-w`; verify that bound and failure of the predecessor. Mean eager degree falls about 20% without changing MPFR endpoints or the policy | Optimality is for a sufficient analytic envelope, not actual interval width or pipeline work. Added producer and optimality-checking cost yields 8 wins/8 losses and median pipeline speed ratio 1.002 |
| L-18 | Established coupling identity, Lean checked and benchmarked in cycle 9 | One shared perturbation and fresh perturbations with identical marginals have identical expected loss/regret on a fixed oblivious full-information input, by linearity. `SharedPerturbation.lean` connects actual pathwise regret to the finite-law model | Joint-law variance, high-probability guarantees and adaptive adversaries differ. No `T B` total-randomness lower bound follows |
| L-19 | Classical potential/discrepancy composition, Lean checked | Actual finite-law two-action regret is at most `log(2)/eta + eta*sum(d²)/8 + D*sum(abs(d))` when its CDF is within `D` of logistic. Bounded-loss and shared-path corollaries reuse the existing smoothness theorem | Folklore ingredients, not a new minimax order. Quantile generator and full general-grid spectral upper bound remain outside formal scope |
| L-20 | Restricted total-randomness frontier, derived composition | The shared-path lower bound gives average regret at least `1/(4*(2^b+2))` on some bounded oblivious input; canonical quantiles give at most `sqrt(log(2)/(2T))+129/(256*2^b)` using `b` total ideal bits. Hence logarithmic total bits in inverse target error suffice and are necessary above the statistical term within this class | Constant-rate fixed-law scalar FPL only. Upper analytic/CDF interface and lower/path bridge are Lean checked; the quantile construction is written mathematics plus executed-coordinate checks. External priority unresolved |
| L-21 | Stronger established baseline, measured | Shared MPFR requests 24 total bits versus fresh eager 1,536–6,144 on 16 unchanged inputs. Median shared speed ratios: 18.07 actor, 21.37 verified pipeline, 1.285 complete cold job versus eager. Complete proof bytes shrink by median factor 2.48 | 48 traces/5,376 decisions and 144 cold jobs; three rotated runs per contract. Cold wins 14/16 versus eager and 13/16 versus lazy. Expected-regret contract only; realized paths differ. Shared-host timings, no confidence intervals, no consistent memory or energy improvement |
| L-22 | Locally derived quantitative feedback attack, complete written proof and exact finite validation | For reused scalar noise with mass `p` in `[-R,R]`, `K=ceil(log2((2R+eta)/eta))` zero-loss probes and prefix `H=ceil(R/eta)+2K+2` force expected regret at least `p*k*a-(R/eta+1/2)/2`, with `k=floor((T-H)/2)` and `a in (1/2,1]`. At 4,096 rounds the 8-bit law has shared expected regret 1,766.831 versus fresh 24.497 | Bounded nonanticipating losses and observable actions; rational loss precision and movement rounds charged. All 256 shared atoms and all 256 fresh feedback histories checked. General causal theorem is not Lean formalized; mechanism/priority relative to adaptive FPL literature unresolved |
| L-23 | Exact risk obstruction, written proof and all-atom checks | On oblivious alternation, shared regret equals `k*1_{0<Z<=eta}`. It has variance `k² p(1-p)` versus fresh variance `k*(F(0)(1-F(0))+F(eta)(1-F(eta)))`, despite equal means | Continuous logistic at `eta=Theta(T^-1/2)` gives shared variance `Theta(T^1.5)` and linear-regret probability `Theta(T^-1/2)`. Not a new high-probability upper theorem or a finite-bit asymptotic with cap held fixed |
| L-24 | Established entropy/majority and interval-sampling tools, reconstructed baseline | For observable binary actions, an adversary charging the conditionally more likely action forces expected regret at least `(T-B)/2` for discrete source Shannon entropy at most `B` bits. Prefix-free fair-bit consumption gives necessary expected bits at least `T*(1-2*epsilon)`; classical fresh dyadic Bernoulli sampling uses fewer than `2T` in expectation when exact current probabilities are available | Complete written arguments; no originality, Lean or new measurement claim. Adversary may use unbounded computation and all past actions; exact CDF/count computation is charged separately. Does not cover deterministic convex-mixture play or substitute differential entropy for a bit budget. The few-probe attack also covers continuous scalar logistic noise |
| L-25 | Locally derived candidate refresh obstruction, complete written proof | For constant-rate scalar FPL held on announced blocks, a causal binary-loss adversary forces expected regret at least `sum floor(L_j/2)/4 >= (T-m)/8`, with arbitrary scalar laws/dependence. Therefore vanishing adaptive average regret needs `m=T-o(T)` refreshes | Actual two-round conditional CDF proof, no bounded-support or density premise. A rational LP certificate and uniform-law witness make the `5/4` local learner-loss constant sharp. Finite causal pair and sharpness are now Lean checked (L-28); arbitrary-law conditional/global theorem remains a paper proof; external priority unresolved |
| L-26 | Locally derived candidate comparison-capacity bound, written proof and exact examples | On the same integer-loss adversary, a held scalar induces at most `2L` block action words conditional on past history. Hence expected regret is at least `(T-sum min(L_j,log2(2L_j)))/2`, including continuous laws | Entropy is of finite comparison patterns, not differential entropy. Announced constant-rate blocks; no unrestricted oracle lower bound. Five exact continuous-uniform cases check 1,445 reachable conditional paths and the actual global comparator |
| L-27 | Candidate matching restricted regret frontier, complete written composition | With common marginal support at most `M`, announced `m` blocks and constant rate, minimax expected regret has order `sqrt(T)+T/M+(T-m)` for horizons divisible by four. A dyadic uniform-midpoint construction gives the upper bound; reuse, finite-law and classical prediction bounds give the lower | Uniform smoothing and the statistical lower bound are established. Matching resource composition/priority needs audit; full upper/history composition remains a paper proof; finite causal local lemmas are now Lean checked. Direct binary sampling removes the prescribed eager full-word overhead, while exact CDF computation remains a resource |
| L-28 | Candidate exact local resource PEP, finite lower/sharpness Lean checked | The maximum over eight causal endpoint-loss strategies is 1+max of the four threshold-band masses. For support at most M, the sharp universal value in this local game is 1+1/min(M,4). Lean proves the actual finite pair lower bound 5/4, the heaviest-atom/cardinality strengthening, and matching one-, two-, three- and four-site witnesses over all eight causal endpoint strategies | Exact four-band identity and refined full-block consequence have written proofs; arbitrary conditional-law/history composition is not Lean checked. Learner-loss sharpness does not give sharp global regret constants. External priority unresolved |
| L-29 | Established uniform/Gini/FTRL tools, general-grid written composition and exact implementation | Uniform scalar smoothing is the conjugate of negative cumulative Gini/CRPS entropy. Spatial-energy regret is at most S/(4 eta)+eta sum E/4+sum V/(2M) for radius one. Dyadic midpoint scores/CDF counts are integer arithmetic; an independent checked hull integrates the entire implicit law | This changes the ATG logistic regularizer; no new tensor-price or entropy theorem follows. General-grid guarantee is not Lean checked. The public rate and common 24-bit cap are fixed, not fully resource optimized |
| L-30 | Measured two-resource improvement with explicit accuracy checks | On 16 original inputs, uniform has certified lower expected regret on 13. Versus logistic eager/lazy/one-time, median complete-job ratios are 3.60/2.78/2.42; both regret and complete time improve on 13/13/12 cases, respectively. All 20 inputs, 124 traces, 17,920 decisions and 372 cold jobs pass the independent auditor | Ratios are local paired three-run medians without confidence bounds. Uniform is worse on three original and all four added binary cases. One-time uniform loses 15/16 warm verified-pipeline comparisons. Complete jobs include distinct policy-audit costs; no full-resource, SOTA, energy or industrial dominance |
| L-31 | Classical exact prefix sampling, implemented with certified minimal stopping | Exact CDF cell counts give the expected first-pure-prefix depth by counting ambiguous dyadic cells. Direct binary count sampling matches cell traces/actions, with expected ideal bits less than two per round; saved total expectations are 376 and 130087/256 versus 6144 full-word bits | Optimality is within a fixed MSB interval representation, not all sampling trees or recycling algorithms. Direct binary improves warm time versus cell, with no consistent complete-job advantage. Generated PRNG words, finite cap and exact CDF work are separate resources |
| L-32 | Candidate law-independent causal lower bound, actual paths Lean checked | A lattice-tracking adversary makes at most two prediction errors against any unchanged real scalar and positive constant rate. Thus pathwise external regret is at least T/2-2; one independent fair initial adversary bit improves the expected bound to T/2-3/2, pointwise in the private scalar | Exact endpoint losses, observable actions and fixed rate. No finite-support, density, entropy or computable-CDF assumption. O(T) updates/comparisons on O(log T)-bit integers and O(log T) mutable bits; not a new unrestricted online-learning lower bound. External priority unresolved |
| L-33 | Candidate constant-remainder frontier and refresh composition, written proof | In the causal endpoint game, minimax regret over all held-scalar laws is T/2+O(1). Classical two-atom tie randomization supplies the upper bound. On announced reuse blocks the tracking learner-loss bound and one global comparator give expected regret at least T/2-3m/2; deterministic tracking gives T/2-2m pathwise | Single-block tracking lower theorem is Lean checked. Classical upper counting and conditional multi-block composition remain paper proofs. The prior capacity bound already gives coefficient 1/2 for m=o(T); the new gain is the O(m) remainder and law-blind attacker. Near fresh sampling the earlier pair lower bound is stronger. No secret-refresh or changing-rate claim |
| L-34 | Candidate exact finite-horizon PEP, written reduction and independent rational certificates | Every real scalar law reduces to 2T comparison-cell masses. Bellman states retain signed state and posterior interval; terminal values use the actual global comparator. Exact examples include V_3=5/4, V_8=13/4, V_24=54371/4868 and V_32=15531/1024 | Specialized endpoint-loss scalar game, not a generic PEP or tensor lower bound. Bellman/sequence-form LP machinery is established. The reduction and LP duality are not Lean formalized; all numerical proposals need exact primal/dual checks. Optimal-law discovery costs are additional resources |
| L-35 | Candidate representation bound, written proof and exact dimension counts | Reachable posterior intervals are tails or single cells, yielding O(T^3) public states. Cumulative masses give O(T^3) inequality coefficients versus Theta(T^4) for explicit direct-weight rows. At T=32 the two matrices have 107180 and 253014 inequality entries respectively, with source equalities/bounds counted separately | Bounds concern these explicit formulations, not all algorithms or minimum possible PEP size. Sparse bases and smaller solver tolerance do not uniformly improve rational certification or complete-job costs. Primary prior-art audit remains open |
| L-36 | Candidate law-blind block profile; one-pair equality Lean checked, composition written | A uniform mixture of four causal pair strategies costs exactly 5/4 pointwise in every held scalar. Choosing pairing or tracking by announced block length gives E R >= sum b(L_j), b(L)=max(floor(L/2)/4,L/2-3/2), hence max((T-m)/8,(T-2m)/4,(T-3m)/2) | The middle facet strengthens the prior coarse maximum for average block length between three and four. Single-pair and single-block actual paths are formal; conditional composition and facet algebra remain paper proofs. Positive constant rate within blocks, announced boundaries, one global comparator |
| L-37 | Candidate finite-expert comparison-learning theorem, complete written proof and independently checked executions | For arbitrary fixed real private offsets and n explicit experts, a law-blind public controller makes at most binom(n,2)+first-error mistakes using one-hot integer losses. Thus E R >= T-floor(T/n)-binom(n,2)-1+1/n. Classical FTL gives W_(T,n) <= T-floor(T/n), fixing the remainder independently of T | General theorem is not Lean formalized; its two-action core is. O(T n^2 log(nT)) bit work and O(n^2 log(nT)) mutable bits. Exact audit covers 1,075 rational vectors, 3,225 executions and 225,600 decisions through n=12, not arbitrary-real proof by sampling. Fixed offsets, lexicographic ties and observable actions; priority and optimal n-dependence open |
| L-38 | Measured certificate-computation Pareto tradeoff with stronger baseline retained | In 48 complete fresh-process jobs, 42 certify and six reject reconstruction. At T=32 the cumulative form uses 107180 versus 253014 inequality coefficients. Against the successful tight-tolerance direct form it uses 132612096 versus 165748736 peak native RSS bytes, but 15.403 versus 9.609 median seconds | About 20% less peak memory with 60% more complete-job time in that comparison; no consistent CPU advantage. Three rotated repetitions per setting on a shared virtual host, no confidence intervals or energy measurements. Rejected jobs are retained but are not valid or faster solutions; denominator bits describe certificates, not learner precision |
| L-39 | Candidate parity-limit theorem, complete written proof; CPEP-C1 resolved at paper level | Put C_p=5/6 for even T and 2/3 for odd T, h=max(0,floor((T-2)/3)). Four periodic causal policies give T/2-C_p <= V_T for every private scalar law. One bilateral-geometric law gives V_T <= T/2-C_p+2^-h. Hence the even/odd gap limits are exactly 5/6 and 2/3 | Operational lower and finite-law upper bounds are Lean checked in L-44/L-47; measure-level minimax and limits are not fully formalized. External priority open. The upper proof charges known mistakes and terminal overshoots via a geometric-tail potential. Whole-horizon static-scalar game only: its terminal-comparator benefit cannot be summed over refresh blocks |
| L-40 | Candidate explicit approximate PEP constructor with independent finite certificates | Four deterministic periodic policy trees and the geometric primal law produce a minimax interval without an LP solve. Dyadic scaling evaluates the primal Bellman problem with integers; the original generic verifier checks the flow, all private-cell payoffs and the upper comparator. Saved evidence covers 22 horizons through 64, 704 pure-cell payoffs and 246070 public states | Intervals are generally not exact minimax values. The proof gives width at most 2^-h, not a new unrestricted oracle or generic extensive-game algorithm. Generic LP-size fields describe an unassembled interoperable formulation. Arithmetic and certificate generation/verification costs are additional resources |
| L-41 | Classical Laplace/geometric law and exact resource composition | The bilateral-geometric cell law is also the integer-threshold law of centered Laplace noise with scale 1/log(2). It has a classical sampler using three expected source bits. Depth cap T-1 preserves the finite comparison law with 2T atoms, expected bits 3-2^(2-T), worst-case T bits and O(log T) stored integer bits | Sampling, CDF differencing and dyadic entropy identities are established. The new candidate content is this law's near-minimax static-game guarantee, not a new distribution, sampler or minimum-entropy theorem. Expected and maximum source bits differ; fractional queries are outside this cell equivalence |
| L-42 | Established order tools, local expert-learning step now Lean checked | ExpertComparisons proves that the lexicographic unit window gives a winning counterfactual decrement, then a permanent integer pair cut for all future cost vectors. Exact opposite tie conventions are regression checked using Fin 2 | Reuses Mathlib's product lexicographic order. This formalizes the local step of L-37; the full finite-expert graph-descent controller and binom(n,2) mistake bound remain paper proofs. No separate sampling/history model is added |
| L-43 | Measured approximate-PEP compute/memory gain, all 27 complete jobs audited | At T=32 and requested interval width 1/1024, explicit construction returns width 5/6144 in 1.270 median seconds versus 9.329 for the faster LP and 14.391 for the smaller-memory LP. Sampled native peak RSS is 70242304 versus 165986304 and 132472832 bytes. All three horizons and three repetitions per setting pass the independent mathematical/resource checks | 7.34 times faster than the faster LP; 47.0% less RSS than the smaller-memory LP. LPs return the stronger exact value. New certificate denominators reach 33 bits versus 21/22, with 64 versus 22 positive masses; no full-resource dominance. Shared virtual host, no isolation/confidence intervals; source hashes and every raw run retained. This is PEP interval computation, not faster AI training or a general optimizer |
| L-44 | Candidate periodic lower bound, complete operational Lean proof | The public controller's actual four-path regret is at least T/2-C_p for every real private scalar, positive constant rate and horizon; each path subtracts its own comparator. Exact normal forms, the terminal overshoot, ceiling-cell reduction and affine tie reflection are proved. Finite weighted-law averaging is also Lean checked | Reuses the existing scalar path model. General private-law integration and the upper/limit theorem remain written proofs. An independent public-clock audit checks 3,072 Lean executions and 188,608 decisions through horizon 128; the full Python program is not formally verified. External priority remains open |
| L-45 | Established Shannon tools, exact information-budget application with written proof | For the infinite geometric law and T>=1, H(K given history, independent adversary coins)=2 Pr(no action change), and observable mutual information equals E N=3-2 Pr(no change)<=3 bits. Each new comparison is fair, so E U=E N/2 recovers the upper proof's mistake budget. Eighty exact periodic-policy profiles pass the independent trace audit | Not a new entropy theorem or Lean entropy formalization. N counts undetermined comparisons; the driver still observes all T actions, with no measured communication gain. Finite comparison equivalence does not preserve latent entropy (F-39). No ATG entropy/height or arithmetic lower-bound transport follows |
| L-46 | Candidate exact fixed-law value, complete written Bellman proof | For T=3q+3+j, the geometric law's worst-case regret is G_T=T/2-C_(T mod 2)+d_j 2^-q, d=(13/24,7/12,5/12). The remainder halves every three rounds. A public remaining-horizon controller attains it; 1,536 exact executions cover 94,304 decisions and 40 expected-value equalities through T=128 | This is the chosen law's value, not the exact minimax value. The upper guarantee is Lean checked in L-47; general attainment and the infinite-law comparison equivalence have written proofs. External priority unresolved; no new distribution or general Bellman principle |
| L-47 | Candidate operational finite-geometric upper bound, Lean checked | Every finite public prediction tree obeys the closed upper bound under the explicit 2T-atom capped law. The proof covers both predictions at all nodes, deliberately wrong known comparisons and terminal overshoots, then links to executed path regret. The existing periodic controller embeds exactly. A billion-round specialization retains its power symbolically | Unit-rate integer-site law; positive-rate rescaling, general measure-level minimax integration and limits remain written mathematics. Reuses existing scalar traces and finite weighted sums. Python actors/checkers are not fully formalized, and the general attaining tree is not yet Lean proved |
| L-48 | Candidate representation separation and compact PEP construction | The exact geometric upper has reduced denominator 2^e with e=Theta(T), so an expanded rational needs Theta(T) denominator bits. A center/coefficient/exponent certificate uses O(log T) bits and avoids explicit graphs, flows and weight lists. All 67 symbolic certificates through horizon 10^100 pass the independent integer specialization checker | Encoding-specific written lower bound, not a lower bound for all exact representations or numerical precision. The compact format reuses fixed verified theorem assets and differs from the generic finite-game proof format. Expansion, proof compilation/replay and deployment costs must be charged separately |
| L-49 | Measured query benefit and explicit setup tradeoff, all 18 jobs audited | At T=32 the same interval [91/6,31063/2048] takes 0.058781 versus 1.191831 median fresh-job seconds: 20.28 times faster with fixed verified theory reused. Sampled worker VmHWM is 13795328 versus 70410240 bytes; proof payloads 1002 versus 32687 bytes | Cached build plus median kernel replay adds 30.269070 seconds. A first-use estimate with that cached setup is 30.327851 seconds, and replay memory peaks reach 3.78 GB. No cold memory dominance; setup peak does not amortize. Estimated time break-even is 27 T=32 calls, excluding clean compilation/installation. Shared host, three repetitions, no confidence intervals or energy/application claims |
| L-50 | Candidate minimum ordinary-precision rule, complete written proof; generic certificate calculus Lean checked | Enclosing both L_T and G_T within width 2^-k requires exactly k or k+1 common fractional grid bits. For k>=1 the extra bit occurs precisely at j=1,k=q or j=2,k=q+1; at k=0 only T=3,5,7 need it. Thus ordinary approximate endpoints use Theta(log T+k) binary bits. All 992 saved certificates through 10^1000 pass an actor-independent sparse checker | External priority unresolved. Classical directed rounding and floor/ceiling optimality are established. Specialized selection rule is a written proof; the Python program is not formally extracted. Minimality concerns enclosing the known analytic interval, not the unknown exact minimax value. Binary arithmetic and decimal JSON costs are distinguished. See [proof](dyadic_pep.md) |
| L-51 | Measured avoidance of expanded intermediates, all 24 jobs audited | At T=10^9,k=64, byte-identical ordinary certificates take 0.073432 versus 1.929427 median fresh-process seconds: 26.27 times faster. Sampled VmHWM is 13209600 versus 235368448 bytes, a 94.39 percent reduction. The baseline materializes a 333333335-bit exact denominator; the direct method materializes none of that geometric power | Comparison is against exact expansion then rounding; other sparse-number implementations might avoid it too. Both methods reuse fixed theorem setup, with build/replay/installation excluded. Direct rounding loses complete-job time at T=10003 and T=1000003. Three shared-host repetitions, no confidence intervals, energy or general optimizer/SOTA claim |

## Planar spectral-price selection

See [the full model, proof and comparison contract](mean_width_selection.md).

| ID | Status | Statement / evidence | Scope / limitation |
| --- | --- | --- | --- |
| D-01 | Candidate finite-oracle composition, complete written proof | For the planar shared-binary-label price W, a rational 4N-gon yields c_N W<=w_N<=W with c_N=2N²/(2N²+1), uniformly over every site subset. Its 2N rational generators give an explicit deterministic approximation modulus | EG's diagonal mean-width identity and polygon approximation are established. General tensor prices still need an evaluable oracle. This is a structured succinct tensor class, not an unrestricted arithmetic or optimization reduction; external priority open |
| D-02 | Candidate adaptive discrete algorithm and resource guarantee | For one mandatory anchor, nonnegative rewards and multiplier, a compact closure graph certifies an epsilon-optimal selection under the true Euclidean price. Final graph size is O(n max(1,sqrt(lambda R/epsilon))) with O(log(nN/epsilon)) fractional capacity bits plus magnitude/input costs. Sparse feasible flow and the polygon certificate bound every subset | Classical maximum closure and nested-chain compression are credited. All adaptive calls are charged. Polygon/graph/controller proofs are written; generic flow weak duality, factor arithmetic and certificate composition are Lean checked. No attainable physical-communication or exact fixed-cardinality guarantee |
| D-03 | Candidate sharp capacity-precision obstruction, written construction; finite coefficient identity Lean checked | A dyadic collinear family has exact directional geometry but dual gap n(2N-1)2^-p; its rounded minimizer's true error is n(2N-2)2^-p for N>=2. Thus the O(nN2^-p) rounding budget has the correct order. Four saved witnesses and all 17 interval certificates audit independently | Specific floored-capacity scheme. Common-denominator and input-bit costs are explicit. Not a lower bound for exact rational flows, alternative rounding schemes or all optimizers. The classical uniform positive-direction circle bound separately gives Omega(delta^-1/2) directions |
| D-04 | Measured compute/memory/certificate tradeoff; all 36 jobs admitted | Six synthetic instances match selected sets, objective intervals and refinement schedules. At n=512, two clusters, chain queries take 1.205405 versus 2.812850 seconds, 2.33 times faster, with sampled VmHWM 58462208 versus 160477184 bytes. Final arcs fall from 504429 to 16309 | Proof payload grows from 123763 to 146844 bytes, 18.65 percent. One small case also has slightly higher sampled memory. Both graphs prune zero-cost thresholds and share the same native kernel. Installation/Lean setup excluded, all refinements/imports/audit/output included. Three local runs, no SOTA, energy or industrial claim |
| D-05 | Candidate all-quota certificate composition; complete written proof and independent checker | Count-preserving coordinate rounding and convex-path labels simultaneously certify the minimum anchored price for every receiver threshold k. With paired-error box width delta and edge margin gamma=m2^-p/2, every optimum and exact-quota policy is certified by [max(0,G_k-delta),G_k+gamma+delta], of width <=2delta+gamma. A four-corner construction attains delta arbitrarily near 2h | [Full argument](count_frontier.md). Convex-polygon DP, mean-width stability and Pareto dominance are classical. Generic cover induction, count/anchor/cost update and interval composition are Lean checked; full geometry/checker is not. External priority unresolved. Prototype m<=64, n<=4096; no improved published k-cluster bound or general tensor oracle |
| D-06 | Measured dominance tradeoff; all 36 new jobs independently admitted | Six instances use identical coarsened geometry, precision and all-quota intervals. At n=376, m=33, Pareto/all-label jobs take 0.777766/1.270424 seconds, sampled executable VmHWM 26996736/42074112 bytes, proof payload 946154/2193089 bytes. This is 1.63 times faster, 35.84 percent lower sampled memory and 56.86 percent fewer proof bytes in that case | Two of six final workloads are slower with pruning; all retained. The initial ledger remains at 9a6e560; timings from different source versions are not pooled. Baseline is our all-count-label implementation, not a port of published geometric software. Complete worker wall includes imports, construction, audit and output; later archive gzip is excluded and makes no query-speed claim. Three shared-host runs, no energy, physical-network or industrial measurement |
| D-07 | Written precision-planner bound and executed scheme separation | Reserving at least half the width budget for edges gives b<=max(0,ceil(log2(8/epsilon))) and p<=max(b,ceil(log2(m/epsilon))). At epsilon=1/16 and K>=7, sites (1/32-2^-K,0),(1,0) make the initial greedy rule need K-1 edge bits; the balanced rule uses b=p=5. Saved K=40,80,140 certificates audit | A scoped separation between these planning rules, not a lower bound on all optimizers. Input and exact rational endpoint bits still scale with K. The independent checker accepts valid old/new certificates. The final benchmark was fully rerun after the guard change; balancing error budgets is a classical numerical principle |

## Arithmetic precision certificates

See [the selective error theorem and constructions](arithmetic_precision.md).

| ID | Status | Statement / evidence | Scope / limitation |
| --- | --- | --- | --- |
| D-08 | Classical inequalities and chord algebra, Lean checked | A polygon witness with j nonexact edges has half-perimeter floor error at most j/(2S2^p). Equal-norm Gaussian-square integer placements have integral chords and exact floors at every integer scale | Reusable finite-sum and local arithmetic theorems; no originality claim. Full geometry, enumeration and Python verification are not formalized by these lemmas. Coordinate and scale bit heights remain charged |
| D-09 | Candidate precision policy, written guarantee and independent executable checker | Witness-driven refinement certifies every quota, uses no greater final extra precision than the common uniform policy, and makes at most p_U+1 queries in the uncapped positive-tolerance model. Integral-distance examples certify p=0 even at epsilon=0; the mixed 3-4-5 example does so despite an unused irrational edge | External priority unresolved. Extra queries can cost more. This is not minimum total bit complexity or an unrestricted optimizer lower bound; prototype caps and the full query history are explicit |
| D-10 | Written sharpness construction and exact finite tests | Strictly convex H=8s+4 lattice polygons with Pell-scaled equilateral edges lose arbitrarily close to H/(2*2^p) under edge flooring; input coordinate height is O(s+p+log(1/eta)) | Standard number-theoretic ingredients. The general construction is not Lean formalized here. Sharpness concerns this estimator; the all-receiver selection is forced and gives no algorithm-independent selection-error lower bound |
| D-11 | Measured precision and proof-size improvement with runtime regressions retained | All 36 jobs and 918 quota certificates audit. On the 64-site integral circle, extra precision falls from 85 to 0 bits, proof payload from 1906757 to 720435 bytes, sampled VmHWM from 31207424 to 28061696 bytes and median complete time from 1.452856 to 1.366235 seconds | Five of six workloads are slower; Pell and cloud retain larger proofs, higher memory and two solves. Three shared-host repetitions, no confidence intervals. Baseline shares the same normalization and quota engine; no published-software, energy, physical-network or industrial superiority claim |
| D-12 | Candidate Gaussian norm-content identities, universal Lean proofs | The norm of the Gaussian gcd of two offsets is the gcd of their three anchored squared distances. The finite analogue equals the gcd of all pairwise squared distances, including the origin | [Proof and scope](gaussian_normalization.md). Euclid, Bézout and quadratic polarization are classical ingredients. Exact external priority remains unresolved. The identities apply to arbitrary integer configurations, not only integral-distance sets |
| D-13 | Candidate primitive-frame height theorem, Lean proof; storage separation written | A finite Gaussian Bézout witness makes an anchored frame simultaneously minimal in each point's maximum absolute coordinate over its integer complex-similarity orbit. The frame {0,(2^k,2^k),(1,0)} shows that increasing maximum bit height by one can save k-1 component-magnitude bits | Theorem minimizes coordinate height, not total memory or wire length. Scalar-factor, sign, length-tag and decoding costs remain separate. The payload example has a written counting proof; external mathematical priority of the height formulation is unresolved |
| D-14 | Exact arithmetic reduction, implemented and independently checked | Gaussian gcd division recognizes integral quotient distances without factoring; one integer quota solve gives exact optimal selections at every quota with a shared algebraic price factor. Numeric output approximates that factor once | [Algorithm and contract](gaussian_normalization.md). New arithmetic theorem interfaces are Lean checked; complete polygon enumeration is executable-certificate evidence. The sufficient recognition class does not include every instance with an exact quota frontier |
| D-15 | Measured proof-size improvement and coordinate/work tradeoff | Ninety jobs and 1,995 quota certificates audit. Four common-radical cases use zero extra edge bits and 51.97–62.71 percent fewer complete proof bytes than the orientation-aware uniform control. At 32 sites, orientation trades coordinate height 15 to 23 bits for labels 28,405 to 4,960 | Scalar output still costs 91 or 96 fractional bits. Complete-time wins occur on two of four accepted cases; both negative recognition cases are slower and have larger proofs. Three shared-host repetitions, no confidence intervals; no general runtime or external-software superiority claim |
| D-16 | Candidate finite bit-budget bound, universal Lean proof | A multiplier preserving a nonzero point's coordinate bit length up to s extra bits has Gaussian norm less than 2*(2^(s+1))². For a primitive frame, zero and one extra bit need only 20 and 96 nonzero multipliers per orientation | [Proof and scope](height_budget_frames.md). Norm comparisons and binary-size facts are classical; exact external priority of the search composition is unresolved. Both orientations and explicit Bézout primitivity are required for the full frame statement |
| D-17 | Exact restricted coordinate/root-count frontier, finite certificates | On reanchored 16- and 32-site common-radical inputs, minimum coordinate budgets 10 and 15 bits force at least three and seven roots in the specified lexicographic path kernel. One additional coordinate bit suffices for one root in both cases | Complete searches check 40 and 192 candidate frames, including reflections. All quota selections remain exact. This is a lower bound for coordinate-realized integer anchored similarity frames in this kernel. Independent projection ordering bypasses that domain (D-21); enumeration and certificate overhead are additional resources |
| D-18 | Stronger arithmetic control and measured proof-size gains | All 144 jobs and 3,192 quotas audit. Oriented distance-content costs, computed without Gaussian gcd, reduce complete proof bytes 59.75–63.94 percent on four common-radical cases against oriented uniform precision. Observed complete-time ratios are 1.024–1.344 | Three shared-host repetitions, no confidence intervals. Distance-only proofs beat joint Gaussian proofs on all four accepted cases; the dominant normalization benefit is not Gaussian-specific. Both recognition failures retain larger fallback proofs; no general runtime or external-software superiority claim |
| D-19 | Exact separation of coordinate and cost normalization, implemented and audited | With unchanged coordinates and path work, joint normalization removes orientation cost factors 65 and 221: edge-unit magnitude falls 17 to 11 bits and 23 to 15 bits, while complete proofs shrink 11.40 and 15.83 percent | Both reanchored median times regress. Packet-format changes also contribute; inherited cases have L=1 and unchanged integer costs. Root-count optimality does not imply minimum labels, proof bytes or complete runtime |
| D-20 | Established planar Gram calculus, two Lean proofs and a written invariance argument | Squared-distance content c divides every z_i conjugate(z_j), and c(aP)=N(a)c(P). Reference products divided by c and their ordinary coordinate gcd give an integer frame and metric factor invariant under nonzero common Gaussian multiplication | [Proofs and scope](projection_gram.md). Permanent IDs ODR-499c0878fe335960831096236b63f6fb and ODR-91834193de6b590882592ae6b1f4f119; originality not claimed. The frame also equals an ordinary product-gcd normalization, so scale removal is not uniquely Gaussian. Full-content Gram divisibility fails in dimension three |
| D-21 | Classical projection control and exact scoped counterexamples | Ordering indices by an integer support direction gives one path root with unchanged 10- and 15-bit stored Gaussian coordinates on the two reanchored inputs. Temporary checker coordinates use 17 and 23 bits; retained labels are 560 and 4,960 | The old coordinate-realized lower bounds remain valid. Separate projection keys are an additional representation and work resource. This is a control on the interpretation of those bounds, not a new unrestricted oracle-complexity improvement or a new separating-hyperplane theorem |
| D-22 | Measured bit-height tradeoff; all 162 jobs and 4,122 quotas admitted | With a common 2,048-bit coprime complex factor, projected Gram takes 0.205052 versus 2.286670 seconds for projected distance, an observed 11.15-fold ratio with identical normalized path work. Proofs use 211,066 versus 289,828 bytes for projected real gcd, 27.18 percent fewer. Projected Gaussian is also fast at 0.216260 seconds but uses 253,950 proof bytes | [Complete cohort and raw runs](projection_gram.md). Gaussian uses fewer geometric bits; Gram has smaller proofs. Small cases regress, time ranges overlap and memory is similar. All methods retain 2,067-bit inputs and 2,089-bit output numerators. Three shared-host observations, no confidence intervals, energy, physical-network, published-solver or application claim; classical reference normalization prevents a uniquely Gaussian interpretation |
| D-23 | Classical multiplicity-cover calculus, three Lean proofs | Twofold covers compose, survive injective common extension, and transfer a runner-up lower bound because one of two distinct dominators differs from the incumbent | [Statement and proof scope](selection_precision.md); main identity ODR-a1a7afec96575ceeaf59f27ecb91c482. Classical k-best/simulation reasoning, originality not claimed. Full convex-path enumeration remains executable-certificate evidence |
| D-24 | Exact certificate-isolation threshold, universal Lean proof | For natural x>=2 and t>=1, floor(t sqrt(x²-1))+1<tx iff t>=2x. Pell singleton sites realize the exact dyadic threshold ceil(log2(2x)) with only two receivers | ODR-a9fc2606ba6654a4a6bc63142b33c0de. Classical integer-root inequalities and Pell arithmetic; specialized priority unassessed with low novelty confidence. This lower-bounds this directed interval certificate, not every exact comparison or optimizer |
| D-25 | Written gap/accuracy composition and independently checked algorithms | Fixed intrinsic unique-perimeter gap gamma admits the sufficient decision precision 2m*2^-p<gamma, independent of common complex scale. Twofold gap policies evaluate selected high-precision edges only after coarse selection; an absolute-accuracy fallback handles ties | [Algorithm, budgets and controls](selection_precision.md). Fixed-p invariance does not remove an accuracy cap or growing input/output bits. Established adaptive arithmetic and k-best ingredients; application priority unresolved. No full Python or unrestricted resource-optimality theorem |
| D-26 | Measured computation/precision frontier; all 105 jobs and 2,265 quotas admitted | At common-factor parameter L=4096, word-budget and uniform two certify all 32 selections with identical 9,020 labels: DP cost bound 60 versus 4,129 bits, median 1.171175 versus 1.704765 seconds and VmHWM 25,333,760 versus 40,337,408 bytes | [All five controls and raw runs](selection_precision.md). Direct accuracy-only control is faster at 0.785473 seconds; eight-bit refinement is slower on six of seven inputs. Compact proofs differ by only 13 bytes. Output roots still reach 8,246-bit arguments and 4,120-bit numerators. Three shared-host repetitions; no global precision, published-solver, application, energy or communication improvement |
| D-27 | Classical signed-bound and proportional-root lemmas, Lean proofs; candidate certificate composition | True-cost onefold covers compose under the existing dominance simulation. Signed integer intervals, common-term cancellation and checked square products certify tied quota optima without a distinct runner-up gap. Four new classical theorem interfaces have permanent IDs in the [study](robust_selection.md) | No originality claimed for interval arithmetic, square-root algebra or dominance. Priority of the specialized all-quota composition is unassessed. Full geometry and Python correctness remain independently checked executable evidence, distinct from the component Lean proofs. Unresolved comparisons retain the accuracy fallback |
| D-28 | Exact half-open certificate threshold, universal Lean proof | For H>=1 and p<=H, floor(2^p sqrt(2^(2H)+1))+1<=floor(2^p sqrt(2^(2H)+4)) iff p=H. Rational planar sites (2^H,1),(2^H,2) realize the two irrational runners | ODR-10f956d6559a5734a48eb9beaf8112f8. Classical root inequalities; exact formulation's priority unassessed with low confidence. This survives half-open endpoint strengthening but bounds only independent root-interval separation. Comparing squared norms immediately orders the singleton distances; no unrestricted precision or optimization lower bound |
| D-29 | Measured proof/memory versus computation tradeoff; 210 jobs and 3,465 quotas admitted | Each true-cost policy certifies all 165 quotas on ten inputs, versus 161 for each twofold control. At L=4096, word onefold uses 517,331 versus 664,893 proof bytes and 22,683,648 versus 25,567,232 sampled VmHWM bytes, with 4,960 versus 9,020 labels | [All seven controls and raw receipts](robust_selection.md). The half-open twofold control is faster: 1.077230 versus 1.306596 seconds. Direct accuracy-only takes 0.684119 seconds. All extra screening, failed refinements, class roots/gcds and high-bit numerical outputs are charged. Three shared-host repeats; internal tradeoff, no general runtime, state-of-the-art, energy, physical-communication or application improvement |
| D-30 | Exact integer-scale and dyadic-band characterizations, Lean proofs | For every natural x and integer t>=1, floor(t sqrt(x²+1))+1<=floor(t sqrt(x²+4)) iff x<2t. Throughout 2^H<=x<2^(H+1), the dyadic predicate holds iff H<=p, with no upper restriction on p | [Proof and scope](squared_selection.md). Generalizes D-28's power-of-two fixture using classical integer-root inequalities. Precise formulation's mathematical priority is unassessed; no unrestricted comparison or optimization lower bound |
| D-31 | Classical weighted-root equivalence, Lean proof; versioned executable filter | For nonnegative weights and radicands, a sqrt(q)<=b sqrt(r) iff a²q<=b²r. After path-term cancellation leaves two opposite-signed terms, exact integer products can certify true-cost domination without finer root intervals | [Algorithm and resource contract](squared_selection.md). Four v2 policies, including a one-pass full-accuracy control, and an independent checker charge every product and its bit length. Tests certify the near-tie fixtures in one solve, including 64/256 receiver multiplicities. General multiradical comparisons retain the accuracy fallback; feasibility alone establishes no runtime or global peak-precision improvement |
| D-32 | Measured internal frontier; all 396 workers and 16,071 quotas admitted | On the 256-receiver, three-site H=4096 near tie, product-eight certifies all 257 optima with one solve: median 0.692360 seconds, VmHWM 23,416,832 bytes and proof 2,901,776 bytes, versus the best earlier adaptive exact control's 0.970009 seconds, 28,930,048 bytes and 3,040,066 bytes | [All eleven policies and raw ranges](squared_selection.md). The stronger one-pass full-accuracy reuse control has median 0.683103 seconds and 25,120,768 sampled VmHWM bytes. Product-eight trades 1.36 percent higher observed time for 6.78 percent less sampled memory; ranges overlap and proof sizes differ only 18 bytes. Output arguments remain 16,403 bits. Earlier policies win elsewhere; three shared-host repeats, no global optimum, external-solver or application claim |
| D-33 | Classical residual square-root certificate and one-correction rule, Lean proofs | Recentered inequalities certify the exact scaled root; a rational correction bracket of width at most one permits one quotient estimate and at most one decrement | [Contract and proof](residual_roots.md). General integer-root and remainder techniques are established. Supplied integer parts are validated; recovering them from an arbitrary radicand is a separate cost. Wider brackets use an expanded-root fallback |
| D-34 | Restricted resource envelope, Lean proof; priority unassessed | For H>=9, 2^H<=r<2^(H+1), d<=4 and t=512*2^H, the correction is at most 1024 and every candidate residual product needs at most 2H+22 bits. The literal floor numerator needs at least 2H+10 bits; the expanded radicand needs at least 4H+19 bits | [Formal scope](residual_roots.md). Classical binary-size and root inequalities. Precision upper and lower bounds match in order for this explicit representation; opaque kernel internals, symbolic representations, general optimizers and runtime optimality are outside the theorem |
| D-35 | Written matching bit-work bound in a restricted output model | On n supplied near-squares in D-34's band, bounded-quotient long division, bounded-factor residual products and literal hexadecimal construction/admission use O(nH) bit work and stored bits. Writing the n required literal numerators takes Omega(nH) work and output bits | [Cost model and argument](residual_roots.md). Conditional on the near-square input contract and ordinary explicit output. No Lean operational-semantics proof, general root lower bound, streaming-memory optimum or physical-network measurement |
| D-36 | Measured numerical component tradeoff; 135 complete workers admitted | On 128 near-squares at H=16384, supplied-seed residual construction and admission have median 0.160934 seconds versus 0.203452 for the strongest seed-recovery control, GMP: 20.90 percent less. Named operands are 32,789 versus expanded controls' 65,555 bits; literal output remains 32,778 bits | [All nine batches, five controls and raw ranges](residual_roots.md). Sampled VmHWM is 17,301,504 versus seeded GMP's 18,743,296 bytes, 7.69 percent less. Proof is 0.15 percent larger than expanded GMP's. Three shared-host repeats; regressions and common trivial branches retained. This is a supplied-near-square numerical interface, with no complete optimizer or application speedup measured |

| D-37 | Classical shared-square-factor threshold, Lean proof and checked cached composition | For natural k,s,d,t, floor(sqrt(k²(s²+d)t²))=kst iff kdt<=2s, including zero cases. If only kd<=2s holds, the seed (ks,k²d) can feed the conditional residual rule. The versioned provider preserves classification/decision/output caches and matrix reuse | [Theorem and executable scope](root_evaluation.md). Permanent ID ODR-1ab95cc385ab541e8f051fead59733ec; literature formalization, originality not claimed. The complete cached composition's priority is unassessed. Canonical seed discovery and every expanded fallback are charged; full Python correctness is outside Lean |
| D-38 | Measured precision/representation tradeoff and a failed general speedup; all 396 complete workers admitted | All 14,280 quota selections certify exactly. On the fine 32-vertex H=4096 circle, named producer/checker root-provider operands fall from 16,440 to 8,248 bits, with literal output still 8,217 bits. Arithmetic full-accuracy proof uses 678,183 versus expanded GMP's 766,607 bytes | [All sixteen inputs, ten policies where applicable and raw ranges](root_evaluation.md). Arithmetic takes 1.129836 versus 1.001832 seconds for coordinate residuals and has a larger proof than the legacy control. On the ordinary circle the earlier Gaussian shared-scalar control wins complete time, proof size and sampled memory. Its 512-bit fine-output cap is an engineering limit; no framework-wide frontier or application advance is established |

## Conjectures and resolutions

| ID | Status | Statement | Falsifiable requirement |
| --- | --- | --- | --- |
| CPEP-C1 | Resolved by the written theorem L-39; operational lower and finite-law upper now Lean checked in L-44/L-47 | For this endpoint scalar-reuse game, the even-horizon gap T/2-V_T tends to 5/6 and the odd-horizon gap tends to 2/3 | Minimax operators, general private-law integration and the limiting statement are not fully formalized. The new exact geometric remainder strengthens the upper certificate. Finite tests are not the proof; primary priority review remains open |


## Rejected or unsupported approaches

- **F-65:** removing large physical root calls does not establish a
  complete-optimizer speedup. On the fine H=4096 circle, arithmetic
  full-accuracy evaluation halves the named provider operand height but
  takes 1.129836 versus coordinate residuals' 1.001832 seconds. The older
  shared-scalar Gaussian route wins time, proof size and sampled memory
  on both ordinary circle controls. A fine-accuracy shared-scalar comparison
  requires lifting its engineering cap; excluding that control cannot
  establish an unrestricted optimization frontier. The largest near-tie
  coordinate and arithmetic providers also have identical root branches,
  so their differing wall medians are not evidence for the factor rule.

- **F-64:** lower residual operand heights do not improve every resource
  or establish an unstructured-root speedup. The largest proof is 2,373
  bytes larger than expanded GMP's, and the supplied-seed method is slower
  than expanded Python on three of nine batches. Identical trivial-branch
  arithmetic has different observed wall medians; excess precision uses
  only fallbacks despite an apparent median gain. Such timings cannot be
  attributed to the residual fast path. A complete optimizer must preserve
  existing root caching and decision/output reuse before claiming a gain.

- **F-63:** an unqualified single-correction estimate can be wrong. For
  r=1,d=2,t=16 it returns 31 instead of floor(16 sqrt(3))=27. The Lean
  regression rejects dropping the rational-bracket condition. Large
  remainders and excess requested precision retain the charged fallback.

- **F-62:** a speed difference against full-accuracy normalization need
  not come from the new product comparison. On the largest scaled irregular
  cloud, product-word performs zero such comparisons. Its 1.212594-second
  median improves the new uniform control's 1.446647, while the earlier
  cover-word is faster at 1.175533. The established intrinsic word allocation
  explains the useful precision choice; this case supplies no new-comparison
  performance advantage.
- **F-61:** avoiding repeated solves does not by itself beat a matched
  one-pass algorithm. On the largest near tie, the full-accuracy control
  reuses all three matrix roots for output, while the adaptive product
  policies compute three additional output roots. Its median is 0.683103
  seconds versus 0.753325 for product-zero and 0.692360 for product-eight.
  Product-eight has lower sampled memory; timing ranges overlap. Ordinary
  output still uses 16,403-bit enclosure arguments. Decision and output
  resources must be assessed jointly.
- **F-60:** two-term exact order does not make arbitrary coarse onefold
  pruning correct. On the unscaled 32-site input, the v2 filter still has
  unresolved comparisons at a deliberately loose zero-bit accuracy cap.
  Exact square products do not decide a general sum of radical terms;
  failed covers remain recorded and cannot authorize exact selection.
  The high-bit near-tie tests also charge 8,195-bit products, so zero
  fractional decision precision is not zero total integer precision.
- **F-59:** half-open endpoints do not remove every intrinsic interval
  bottleneck. On D-28's two irrational runners with H=128, both half-open
  twofold and word-initialized true-cost onefold require p=128 and nine
  solves. Their DP bound exceeds 256 bits despite a nominal 60-bit initial
  allocation. Squared-norm comparison bypasses this restriction, so the
  experiment rejects a universal word-size interpretation of the filter,
  not the existence of a better exact comparison algorithm.
- **F-58:** one retained path does not imply faster complete execution.
  Word-initialized true-cost covers screen 87,328 comparisons on the
  largest input and are 21.29 percent slower than half-open twofold despite
  smaller proofs and memory. Zero-bit initialization is slower on nine of
  ten inputs against that control; repeated solves and class caches are
  retained in the ledger. Lower label counts or fractional precision alone
  do not prove minimum computation.
- **F-57:** identical-radicand cancellation misses valid geometric ties.
  With anchor zero and the proportional-root workload in D-27, quota three
  has a rectangle of perimeter 2sqrt(2)+2sqrt(8) and a segment of perimeter
  2sqrt(18), both equal to 6sqrt(2). Common Gaussian content is one. The
  signature-only filter misses this optimum at its accuracy cap; checked
  proportional-root identities fix it. Marginal interval failure and the
  stronger attained-hull certificate are both tested; the former source
  implementation remains in Git history.
- **F-56:** the Pell threshold for strict closed-endpoint separation is not
  a lower bound even for all interval certificates. At p=0 the first
  perimeter has C_1=2x-2 and two nonexact edges, while C_2=2x. Its true
  perimeter is strictly below C_1+2=C_2. Using this half-open endpoint
  already certifies a unique optimum without refinement. D-24 remains a
  correct theorem about the stricter test; the saved version-one policy
  and benchmark history are retained. Six Pell regressions check this
  limitation independently of the controller.
- **F-55:** removing high-bit scalar costs from a path certificate prevents
  a decision-bit reduction from automatically becoming a proof-size gain.
  At L=4096, uniform two and word-budget proofs are 664,070 and 664,057
  bytes despite 4,129- versus 60-bit DP cost bounds. Both use the same
  compact encoding and retain high-precision numerical output.
- **F-54:** fewer decision bits do not guarantee less complete work.
  Eight-bit initialization performs two solves on the scaled irregular
  inputs and takes 1.837302 seconds at L=4096, versus uniform two's
  1.704765. The direct accuracy-only control takes 0.785473 seconds.
  Exact-selection information and total-accuracy runtime are different
  comparison contracts.
- **F-53:** a two-best gap test does not handle all equal-cost classes.
  Irrational tied optima on the square force the accuracy fallback even
  after common scaling. An unscaled 32-site accuracy cap also stops with
  only 31 exact-selection certificates out of 32. Positive-gap hypotheses
  and actual stopping schedules remain necessary.
- **F-52:** common scale does not remove every precision bottleneck.
  The Pell family needs p>=ceil(log2(2x)) for its directed singleton gap
  certificate, although symbolic squared-distance comparison can decide
  the same order immediately. Largest scaled outputs still require
  4,120-bit numerators. Neither a certificate-specific obstruction nor
  small DP words establish unrestricted optimization or peak-bit bounds.
- **F-51:** integral full-content Gram coordinates do not extend from the
  plane to arbitrary dimension. For v=(1,1,0) and w=(1,0,1), the anchored
  squared-distance content is two but their inner product is one. The
  complete numerical counterexample is Lean checked. Polarization only
  guarantees divisibility of twice the inner product in general dimension.
- **F-50:** a lower bound for coordinate-realized lexicographic frames is
  not a lower bound for arbitrary index ordering. Independent projection
  gives one root at the unchanged minimum stored-coordinate heights of
  10 and 15 bits. Sort keys and temporary checker coordinates grow to
  17 and 23 bits; excluding these resources would conceal real work.
- **F-49:** fewer path roots need not mean less path work. At the same
  15-bit coordinate and edge-unit heights, the 32-site fixed-budget search
  reduces roots from eight to seven but increases labels from 28,405 to
  44,730, full proof bytes from 459,466 to 654,994, and the observed median
  complete time from 0.491716 to 0.670955 seconds. Complete candidate search
  does not make this root proxy an optimizer of total work.
- **F-48:** unit and norm-two multiplier searches do not cover a fixed
  coordinate bit budget: 2+i sends (9,3) to (15,15) with the same four-bit
  maximum coordinate. Reflections must also be included when claiming a
  lower bound for both orientations; the 32-site fixed-budget minimum is
  seven roots, while the unreflected search alone gives eight.
- **F-47:** primitive Gaussian normalization need not minimize the quota
  dynamic program's work. On the reselected 32-site anchor, the primitive
  frame has eight roots and 28,405 labels; a rationally rotated frame has
  one root and 4,960 labels at greater coordinate height. Unit rotations
  alone do not remove this effect. Height optimality and scalar precision
  are insufficient grounds for a runtime-optimality claim.
- **F-46:** a positive nonexact-edge count among available anchored hulls
  does not force positive precision for the optimal quota certificates.
  The mixed 3-4-5 placement has an unused sqrt(17) edge but exact p=0
  certificates at every quota. A global worst-case margin is sufficient,
  not necessary. See D-09 and the independent arithmetic checker.

- **F-01:** using an integral of flattening log ranks as a spectral point on
  arbitrary tensors fails the direct-sum/sum rule. The tensor papers give
  explicit counterexamples. Keep exact code-tensor formulas within their class.
- **F-02:** transferring tensor-network lower bounds to arbitrary distributed
  optimizers without an explicit reduction is unsupported. Message encoders and
  nonlinear optimization updates are not automatically local tensor restrictions.
- **F-03:** scalar triangle bounds are not uniformly resource-optimal precision
  certificates; P-02 disproves a bounded additive-bit approximation even with
  two coordinates and one error channel.
- **F-04:** greedy marginal-error reduction alone is not an optimality proof.
  P-03 reports optimality only when a global certificate matches or a finite
  search completes; the independent verifier does not trust search-status flags.
- **F-05:** adding more linear test directions does not make the directional
  relaxation complete for integer bits. P-06 excludes every finite choice of
  directions, not just those found by the numerical LP. Squared-error structure
  can strengthen it; generic cases still need stronger certificates or search.
- **F-06:** the entropy functional and isotonic algorithm in O-01 are not new;
  the bibliography records the identified prior art. A spectral interpretation
  does not establish mathematical priority for its ingredients.
- **F-07:** a fast spectral prox and grid-independent rounding envelope do not
  imply uniform `l1` conditioning. O-04 exhibits quadratic deterioration on
  refined uniform grids; the spatial cumulative metric is materially different.
- **F-08:** exact rational certification is not a runtime improvement over an
  optimized C PAVA. The benchmark includes that stronger baseline and records
  planning and verification overhead separately.
- **F-09:** fractional-bit savings do not equal complete communication savings.
  Q-04 counts an actual packet and finds zero savings on three sparse cases.
  Its 14.49% dense-case reduction and O-03's 29.25% refer to different models.
- **F-10:** an optimal precision budget alone cannot certify regenerated
  decoding. Equal-cost plans can change field boundaries; Q-04 verifies the
  canonical tie order and tests a swapped optimal allocation.
- **F-11:** smaller packets do not establish lower compute, memory or energy
  in general. Regeneration consumes compute; rational numerators/denominators
  and peak Python allocations are reported separately. Energy is unmeasured.
- **F-12:** a distribution codec does not improve the decision channel when the
  application needs one action. All five learners here transmit 4,448 bits per
  horizon. Full feedback and training inputs are additional common data.
- **F-13:** removing `log n` from a fine-Hedge comparison is not a new minimax
  order. The hierarchical spatial baseline already has a dimension-independent
  classical guarantee and often achieves lower measured regret.
- **F-14:** a mathematically equivalent floating-point sampler need not replay
  the executed finite policy. A one-ulp tree example gives different path and
  flattened-CDF decisions; the benchmark enumerates actual branch arithmetic.
- **F-15:** warm online speed does not establish lower first-job compute.
  Table verification and exact-audit-based training can dominate the scalar
  learner's runtime. Both cold and training-inclusive costs are retained.
- **F-16:** the fixed-law theorem does not impose an unrestricted expected-bit
  lower bound. Classical variable-length Bernoulli sampling can use two bits
  in expectation while having unbounded stopping depth. Computing its policy
  comparisons is a separate numerical/computational resource.
- **F-17:** a large finite support is not a literal-table memory lower bound.
  On-demand quantiles represent the same law without storing every atom;
  both eager and lazy cycle-6 baselines use this representation.
- **F-18:** fewer random bits need not reduce computation. Exact prefix-CDF
  comparisons make the dense quadratic sampler slower and increase traced
  allocation. Rounding comparison inputs helps some cases but hurts others.
- **F-19:** six guard bits leave room for finite CDF remainder bounds in
  L-08, while four guard bits can exhaust the width allowance at a rounding
  tie. Tests reject a certificate that ignores this remainder budget.
- **F-20:** dense active support does not force high expected decision-bit
  cost. Positive quadratic states can have arbitrarily clustered boundaries.
  The 256-site small-amplitude cases have expected-bit upper bound 3.500775,
  versus 11.49405 from the maximum-support-only tail sum.
- **F-21:** a fixed four-level prefix cutoff is not uniformly faster. It
  beats full dyadic lazy on seven of sixteen cases and loses on nine;
  optimizing eager generation also erases many earlier lazy timing gains.
- **F-22:** replacing a canonical approximate-log midpoint by a correctly
  rounded true logit need not preserve a finite program's decisions.
  An exact one-grid-step counterexample satisfies both CDF budgets yet
  reverses a bounded two-action decision. The stronger leaf checker rejects
  the noncanonical replacement. See `dyadic_sampling.md`.
- **F-23:** an apparently exact rounding API can return a finite-precision
  value. `gmpy2.floor` returns MPFR; at 19-bit precision it corrupts the
  large canonical index. Explicit integer quotient rounding and context
  restoration fix the integration error; this identifies no library defect.
- **F-24:** lifetime `ru_maxrss` can inherit a parent's pre-exec peak and
  cannot isolate the new worker's address space. A reproduction gave
  139,520 KiB versus current-executable `VmHWM` 8,396 KiB. All cold jobs
  were remeasured using `VmHWM`; native/shared RSS is still not kernel-only
  or unique physical memory.
- **F-25:** a smaller analytic certificate does not guarantee less total
  verification work. L-17 includes the extra optimality checks and shows
  no consistent pipeline speed gain. Actor-only improvements also need not
  survive imports and common expected-policy audits.
- **F-26:** fresh per-round sampling is an unnecessarily expensive baseline
  for expected regret on oblivious full-information inputs. One-time FPL
  removes repeated quantile work and reduces total random bits. This is an
  established principle, not a new algorithmic discovery.
- **F-27:** equal marginal expected regret does not preserve risk or adaptive
  guarantees. A causal bounded-loss attack obtains linear shared-noise regret;
  oblivious alternation already gives much larger shared variance. Faster
  execution alone cannot justify reusing the draw under a different contract.
- **F-28:** shared and fresh executions induce different adaptive loss-history
  laws. Reusing shared-history frequencies for fresh draws or fixing a random
  comparator gives an invalid comparison. The new audit uses fresh feedback
  probabilities and branchwise comparators. With independent current draws,
  conditional averaging using the actual fresh history law is valid; the
  fixed-list Lean theorem does not itself formalize that extension.

- **F-29:** repeating the probe attack over reuse blocks does not improve
  the full-feedback entropy lower bound L-24. Block regret lower bounds
  also cannot simply be added against a global comparator. Further novelty
  must concern a stated observation, computation, representation or adversary restriction,
  rather than ignoring this stronger classical baseline.
- **F-30:** continuous-source entropy does not make an unchanged scalar
  score perturbation equivalent to fresh per-round information. On integer
  losses its block comparison patterns have finite capacity. The direct
  reuse obstruction L-25 concerns this algorithmic representation and also
  applies to continuous laws; it does not assert an infinite-bit lower bound
  for every implementation of the same marginal policy.

- **F-31:** eliminating transcendental arithmetic does not preserve the
  optimization policy or uniformly improve accuracy. Uniform FPL has worse
  expected regret on 3/16 original cases and all four binary additions at
  the fixed public rates. The general ATG interpretation is also lost.
- **F-32:** fewer decision bits need not improve runtime when quantile
  arithmetic is cheap. Uniform cell sampling loses all sixteen warm actor
  comparisons against eager integer sampling, despite large bit savings;
  direct binary sampling has no consistent complete-job advantage.
- **F-33:** a common 24-bit cap is not an optimized binary representation.
  For power-of-two loss/rate denominators a and q, capacities divisible
  by 2qa already reproduce every continuous-uniform action probability.
  A smaller-word baseline and published exact samplers are still needed
  before claiming a resource-optimal implementation.

- **F-34:** minimizing the sharp local learner-loss PEP need not minimize
  external regret. In the actual two-round endpoint game the regret value
  is max(2a+b,c+2d), with optimum 1/2 at two middle-band atoms. Every
  four-band learner-loss minimizer instead has regret 3/4. The full
  branchwise-comparator calculation and all-eight-strategy checks are in
  perturbation_refresh.md and the tests; it is not a Lean theorem.

- **F-35:** LP success and tighter numerical feasibility tolerance are not
  exact certificates. At T=32, default weights failed rational flow while
  cumulative masses passed; tightening both tolerances reversed that result.
  Every rejection is retained. A numerical basis changes reconstruction
  behavior without changing the mathematical game optimum.
- **F-36:** a simple geometric-tail formula inferred from T=12 and T=18
  predicts V_24=2837/254, but the exact certified value is the smaller
  54371/4868. This rejects the proposed closed form, not the separate
  parity-limit conjecture. Finite patterns are not theorem proofs.
- **F-37:** equal probe-index marginals do not make finite-horizon policy
  mixtures interchangeable. Mixing always-flip, parity-flip and never-flip
  probing equally, with a fair first prediction, fails the intended bound
  at T=16,K=-5. Its six actual regrets are 6,7,10 and 4,6,9, averaging 7
  below 43/6. Balanced alternating modes avoid this terminal-delay failure;
  their four complete trajectory normal forms prove L-39's lower bound.
- **F-38:** reweighting the four fixed periodic policies cannot recover
  every exact finite-horizon value. For T>=8, symmetry and the r=0,1
  affine payoff constraints bound this family's best universal lower
  certificate by T/2-C_p, which its chosen weights attain. At T=8 the
  full game's exact 13/4 is strictly larger than the family value 19/6.
  Richer policies are needed to close that certificate gap; this is not
  a lower bound for all adversaries with four support points.
- **F-39:** identical finite comparison histories do not imply identical
  private-seed or posterior entropy. At T=1 the capped geometric law is
  uniform on {0,1}, and its first fair label leaves zero seed entropy.
  The infinite geometric law gives exactly the same label but leaves two
  posterior bits. Observable information is one bit in both cases. The
  infinite-law posterior budget cannot be assigned to the capped latent
  variable; the trace auditor regression retains this exact counterexample.
- **F-40:** an exact expanded-rational representation lower bound does not
  imply the same precision cost for approximate ordinary output. At T=10^9,
  a 64-bit accuracy request has a 64-bit fractional grid certificate despite
  the exact upper denominator's 333333335 bits. Avoiding that intermediate
  is also not a uniform complete-job speed gain: at T=10003 the direct
  method takes 0.061042 versus 0.053720 seconds. The precision theorem and
  resource comparison retain both distinctions.
- **F-41:** unanchored mean width with value zero on the empty set is not
  submodular: two singleton prices vanish while their union can have price
  one. The mandatory anchor permits the positive-projection closure model.
  EG Proposition 5.2 only asserts intersecting-set submodularity.
- **F-42:** supplying an int64 sparse capacity array does not establish a
  64-bit native maximum-flow computation. SciPy 1.17 casts to int32, and a
  two-node capacity 2^35 returned zero in the local probe. Explicit native
  range checks and an exact integer fallback retain valid certificates;
  the representation limit is not a new max-flow result or a library rewrite.
- **F-43:** price multipliers cannot recover every cardinality optimum.
  With anchor zero and sites (1,0),(7/25,24/25), singleton prices are one
  and the joint price is 8/5. For all real lambda,
  min(0,8lambda/5-2)<lambda-1. The scalar inequality is Lean checked;
  exact rational norm tests check the geometry. The reward algorithm
  therefore does not replace the primary fixed-cardinality outlier algorithms.
- **F-44:** directed lower rounding can destroy a geometric metric and its
  monotonicity under hull inclusion. For (0,0),(2,3),(10,10), unit-floored
  edge lengths are 3,10,14. The outer triangle's lower-unit perimeter 27 is
  smaller than the endpoint segment's 28. The all-quota proof enumerates
  at-least-k hulls and uses true mean-width monotonicity only for the upper
  policy guarantee. Exact-k equivalence is not assumed for the floored price.

- **F-45:** the first coordinate grid satisfying 2delta<epsilon need not
  give resource-bounded edge precision. With epsilon=1/16, K>=7 and two collinear
  receivers (1/32-2^-K,0),(1,0), its residual budget is 2^(1-K), forcing
  p>=K-1 and rejecting K=140 at the cap. Requiring 4delta<=epsilon instead
  accepts b=p=5. This repairs the claimed edge-bit bound; exact input and
  displacement endpoint bit heights remain charged.

No conjecture has been promoted to a proved theorem by a benchmark. No claim
of a world-first discovery, stronger unrestricted oracle complexity, general
integer-optimization improvement, or practical AI acceleration is established.
