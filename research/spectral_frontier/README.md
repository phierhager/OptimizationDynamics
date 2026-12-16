# Certified count–price frontiers

This finite planar prototype computes an additive-epsilon interval for the
shared-label tensor price at every receiver quota. The price is half the
Euclidean hull perimeter. Read the [model and complete written proof](../../docs/research/count_frontier.md)
and [validation record](../../docs/research/VALIDATION_CYCLE17.md) for proof,
novelty and measurement scope.

Python 3.12's standard library suffices; no optimizer or geometry package is
required. The baseline keeps all count labels; `pareto` removes dominated
labels at the same polygon state. Both use identical coordinate/edge precision
and produce identical all-quota intervals.

The balanced planner spends at most half the interval tolerance on coordinate
error, reserving at least half for edges. Saved `planner_40.json`,
`planner_80.json` and `planner_140.json` certify the precision-cancellation
regression: five edge bits suffice where the initial greedy rule needed
39, 79 or (beyond its cap) 139. Rational input bits are still charged.

```bash
python3 -S research/spectral_frontier/verify_resources.py \
  research/spectral_frontier/results/frontier_resources.json.gz
python3 -m unittest discover -s research/spectral_frontier -p 'test_*.py' -v
```

From this directory:

```python
from fractions import Fraction
from frontier import solve
from query import select
from verify_frontier import verify

instance = {"anchor": ["0", "0"], "points": [["1", "0"], ["7/25", "24/25"]]}
certificate = solve(instance, Fraction(1, 32), "pareto")
verify(certificate)  # independent orientation and integer-square checks
indices = select(certificate, 1)  # exactly one receiver, epsilon optimal
print(certificate["profiles"], indices)
```

The certificate stores weighted grid cells, every root's dominating label
cover, and polygon policies. It supports interior anchors, collinear boundary
sites, duplicate receiver locations and quota zero. Limits are n<=4096,
m<=64 cells including the anchor, b<=32 coordinate bits and p<=128 edge bits.
Inputs exceeding a limit are rejected. Validity never assumes that floored
lengths form a metric.

`benchmark.py` regenerates six declared instances, two methods and three
rotated fresh-process runs per method, writing `results/frontier_resources.json`.
Its five timed sources (`grid.py`, `frontier.py`, `instances.py`,
`verify_frontier.py`, `benchmark.py`) are frozen to the saved ledger; editing
them invalidates source admission. The saved artifact is a deterministic gzip
of that JSON, without changing its mathematical content or source bindings.
Archive compression happens after timing and is not a query-cost improvement.

Whole-job time includes process/import costs, construction, independent audit
and worker output. RSS is current-executable VmHWM sampled after proof
serialization and before final worker output. Proof bytes include the input,
grid, label tables, polygon policies and audit. Three local runs do not
establish general speed significance; sparse-cloud regressions and the
weighted small-case slowdown are retained. Published geometric algorithms,
energy and physical communication are not benchmarked here.
