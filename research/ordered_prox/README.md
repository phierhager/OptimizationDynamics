# Ordered spectral prox research

An exact structural solver for the collinear, rank-one specialization of ATG
Theorem B.1, with a classical cumulative-entropy/PAVA interpretation and a
certified mixed-precision logit stage. PAVA and cumulative paired entropy are
established; no priority claim is made for those ingredients.

From the repository root, with the pinned NumPy/SciPy requirements:

```sh
python3 -m unittest discover -s research/ordered_prox -p 'test_*.py' -v
python3 research/ordered_prox/benchmark.py
python3 research/ordered_prox/verify.py research/ordered_prox/results/ordered_frontiers.json
lake build --wfail OptimizationDynamics.Complexity.Precision.OrderedProx
lake build --wfail OptimizationDynamicsTest.OrderedProx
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

The benchmark includes standard SciPy PAVA and charges planning and rational
verification separately. The rational pipeline is slower than standard PAVA.
Comparisons with a generic constrained optimizer illustrate a mathematical
reduction, not an improvement to state-of-the-art isotonic regression.

See [the proofs and limitations](../../docs/research/ordered_prox.md),
[results registry](../../docs/research/RESULTS.md), and
[bibliography](../../docs/research/BIBLIOGRAPHY.md).
