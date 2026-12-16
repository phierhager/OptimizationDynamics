# Certified precision allocation

An offline research prototype for assigning integer error bits to a **fixed**
linear optimization dynamics with a known terminal error model. It minimizes
weighted bits, not wall time. It does not model IEEE mantissas, rounding bias,
underflow, hardware energy, or changing the optimizer itself.

Run from the repository root with Python 3.12 and the packages pinned here:

```sh
python3 -m unittest discover -s research/precision -p 'test_*.py' -v
python3 research/precision/benchmark.py
python3 research/precision/verify.py research/precision/results/small_frontiers.json
lake build --wfail OptimizationDynamics.LowerBound.Precision.Scalarization
lake build --wfail OptimizationDynamicsTest.Precision
```

The saved JSON contains complete rational inputs, schedules, directions, dual
multipliers, lower bounds, and worst squared errors. The last Python command
uses the standard library and imports neither the optimizer nor its numerical
dependencies. It recomputes feasibility by enumerating every error-sign vertex;
this costs exponential time in the number of scalar error channels.

`allocation.py` discovers nonnegative multipliers with a numerical LP, then
rechecks the resulting rational certificate over **all** integer precision
levels. It can fall back to bounded integer search. A node limit produces a
feasible incumbent with an explicitly unresolved optimality gap. The verifier
never trusts a saved assertion that search completed. All ten saved cases
have matching certificate bounds and need no integer search.

The aligned control has no improvement over the triangle-bound allocator.
The quadratic examples keep the objective, horizon, uncertainty model, and
accuracy target fixed while comparing schedules. Uniform precision is tuned
using the exact geometric model, making it a stronger baseline than a
triangle-bound uniform schedule.

Two quadratic cases assume a known solution-relative transient. The
`gradient_residual_bound` case instead computes its noise budget from the
initial gradient and a strong-convexity bound, without the solution or its
exact transient. Generators and precision schedules still require offline
construction; their cost must be included in any future runtime comparison.

The tests also include a two-channel case where **no** linear directional
certificate can close the integer gap. Exact search proves a two-bit optimum,
and `orthogonal_lower_bound` supplies a stronger squared-error bound with the
same rounded value. The generic JSON verifier currently covers linear
certificates; the squared strengthening has a separate exact test and Lean proof.

See [the mathematical note](../../docs/research/precision.md),
[results registry](../../docs/research/RESULTS.md), and
[source investigation](../../docs/research/tensor_geometry.md).
