# Research results registry

16 December 2026. **Proved** describes mathematical validity; **candidate**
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
| S-01 | Research lead, unverified primary source | Filtered rank heights, subgradients, and entropy allowance may supply structured certificates for selection/resource allocation | Ulam PDF inaccessible, ACU source not audited, no arithmetic existence claim |
| O-01 | Derived mathematical bridge, proof on paper and independent numerical checks | ATG B.1 in collinear rank one equals the conjugate of negative cumulative paired Shannon entropy. A classical PAVA solves its prox in linear arithmetic work. See `ordered_prox.md` | Entropy and PAVA are established; full bridge is not yet a Lean theorem and no priority claim is established |
| O-02 | Candidate precision composition, analytic components Lean checked | Exact pooling, dyadic logit rounding, and order repair give objective gap ≤`Σ D_B 4⁻ᵇᴮ/32`; a rational verifier checks actual repair and optimal unit-cost bits for this envelope | Final sigmoid/output rounding, metadata, integer/sign bits, and actual-error-optimal digit choices are excluded |
| O-03 | Measured model improvement | Eight ordered-prox instances pass exact structural/precision verification. At 1,024 dense sites: 7,238 versus 10,230 fractional bits for the same `2⁻²⁴` envelope, about 29.25% less | Rational pooling/certification is slower than standard SciPy PAVA. Generic-optimizer comparisons are not state-of-the-art PAVA speedups |
| O-04 | Locally derived sharp geometry, paper proof | Best `l1` strong-convexity constant is `(Σ 1/d_i)⁻¹`, hence `S/(n-1)²` on a uniform grid. An explicit Hessian construction approaches equality | Lean formalization and full prior-art audit pending; refutes an unqualified dimension-independent `l1` acceleration claim |
| O-05 | Standard FTRL specialization and precision consequence, paper proof | Spatial loss energy gives regret ≤`S ln(2)/η + η Σ E(g_t)/8`; repaired uniform `b`-bit logits add at most `LS T 2⁻ᵇ/8` for `L`-Lipschitz losses | Full-information model; online implementation and complete formal proof pending. `sqrt(T)` minimax order is classical, not newly discovered |

## Rejected or unsupported approaches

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

No conjecture has been promoted to a proved theorem by a benchmark. No claim
of a world-first discovery, stronger unrestricted oracle complexity, general
integer-optimization improvement, or practical AI acceleration is established.
