# Confidence from original finite irreducibility

[FiniteVariance](../../OptimizationDynamics/Probability/FiniteVariance.lean) identifies
mathlib's native variance of each actual original transition row with
`K(b²)(s) − (Kb(s))²`. Finite observables have the native second moments needed
by `variance_eq_sub`. `rowVarianceBound` is the finite maximum of these native
variances, represented as a nonnegative real. It bounds every original row and
is no larger than `‖b‖²`. No variance certificate is an input.

[IrreducibleConcentration](../../OptimizationDynamics/Convergence/MarkovChain/IrreducibleConcentration.lean)
takes only original finite stochastic rows and native graph irreducibility.
The [constructed Poisson solver](FINITE_IRREDUCIBLE_POISSON.md) supplies the unique
original invariant law and a centered original bias for every observable. The
existing actual-path concentration theorems then give:

- An exponential empirical tail with a positive chain-dependent constant `C`
  valid for every observable and initial probability. Its endpoint correction
  is `2 C‖f‖/N` and its exponential denominator is `8(C‖f‖)²`.
- A Bernstein empirical tail using the actual constructed bias norm and the
  finite maximum of its native original row variances. Its endpoint correction
  is `2‖b‖/N`; the denominator is `4 rowVarianceBound + 4‖b‖ε`.
- A time-uniform Freedman bound with the random budget
  `∑_(k<N) Var[b; K(X_k,·)]`, at every positive horizon.
- All-time self-normalized confidence whose radius is selected from that
  actual native row-variance sum. No deterministic variance budget or
  variance-level choice is assumed.

All four results concern the actual **original** trajectory measure from every
native initial probability. The centered original bias is constructed before
the initial law, horizon or confidence parameters are chosen. Periodic original
chains are included. The holding chain is used only inside the Poisson solver.
The proofs reuse the existing martingale, conditional-variance, endpoint and
peeling arguments; no new concentration engine is introduced.

[Regressions](../../OptimizationDynamicsTest/Probability/IrreducibleConcentration.lean) start with
the original two-state rows `(3/4,1/4)` and `(1/2,1/2)`. Original invariant
equations give `(2/3,1/3)`. For the true-state indicator, centering and the
original Poisson equations compute the constructed bias `(-4/9,8/9)` and norm
`8/9`. The actual native row variances are `1/3` and `4/9`. Their maximum `4/9`
is smaller than the squared bias norm `64/81`. Tests obtain explicit Bernstein
constants and use the state-dependent variance sum in both all-time bounds,
starting from the raw irreducibility result without supplying a bias.

A periodic toggle gives a separate regression. The raw theorem constructs its
centered bias `(-1/4,1/4)`. The native original row variances and their maximum
are zero, despite its nonzero bias norm. Its actual empirical tail retains the
correct endpoint correction and zero-variance Bernstein denominator.

The scope is bounded real observables on finite irreducible chains, with the
conservative constants of the shared engines. General Harris-chain criteria,
unbounded observables, vector/matrix confidence and sharper constants remain
further scope. All earlier pinned statements and the toolchain are preserved.
