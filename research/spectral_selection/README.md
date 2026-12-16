# Planar shared-label selection

Minimize a binary shared-label spectral price minus modular rewards over
optional planar sites, with one mandatory anchor. The source price is half
the convex-hull perimeter. Rational inscribed polygons, classical closure
graphs and feasible-flow certificates give explicit absolute optimality gaps.

From the repository root:

```sh
python3 -m pip install -r research/spectral_selection/requirements.txt
python3 -m unittest discover -s research/spectral_selection -p 'test_*.py' -v
python3 research/spectral_selection/run_cases.py
python3 -S research/spectral_selection/verify.py research/spectral_selection/results/selection.json
python3 research/spectral_selection/benchmark.py
python3 -S research/spectral_selection/verify_resources.py research/spectral_selection/results/selection_resources.json
lake build --wfail OptimizationDynamics.Complexity.Certificates.FiniteCut
lake build --wfail OptimizationDynamics.Complexity.Precision.DirectionalRounding
lake build --wfail OptimizationDynamics.Geometry.MeanWidth.ApproximationBudget
lake build --wfail OptimizationDynamicsTest.MeanWidthSelection
```

The saved cases separate requested-epsilon certificates from intentionally
coarse rounding-loss witnesses. Both have independently checked global
objective intervals. The checker uses only Python's standard library and
imports no graph optimizer or producer.

The compact chain and ordinary membership representations solve the same
directional selection problem. The benchmark charges every adaptive graph
query, native import, exact audit and proof output; installation and Lean
setup are separate. Backend capacities and source flow are range checked
before using SciPy's 32-bit native flow; larger values use an exact integer
fallback. The implementation limits resolution to 256, capacity precision
to 128 bits and sites to 4096.

The [complete mathematical argument](../../docs/research/mean_width_selection.md)
states the geometry and precision bounds, sharp rounding-loss family and
formalization scope. These are reward-based spectral-price selections;
fixed-cardinality removal and attainable physical communication costs require
separate results. Convex geometry, threshold-chain compression and max-flow
are established tools. External priority and broader application comparisons
remain open.
