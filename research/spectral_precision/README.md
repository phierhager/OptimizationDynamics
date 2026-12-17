# Arithmetic quota precision

The [mathematical note](../../docs/research/arithmetic_precision.md) gives the
contract, selective edge-error theorem, exact-distance examples and limitations.
The existing `spectral_frontier` solver and checker are composed without edits.

```sh
python -m unittest discover -s research/spectral_precision -v
python research/spectral_precision/audit_resources.py
```

To regenerate measurements after committing the five benchmark sources:

```sh
python research/spectral_precision/benchmark_precision.py
python research/spectral_precision/audit_resources.py
```

The saved gzip ledger contains every query, certificate, raw run and source
hash. The resource auditor imports the independent certificate checker and
no producer. Additional fractional edge bits, input/scale heights, all solve
counts and sampled process memory are separate resources. Exact p=0 results
do not imply zero total precision or general optimality of the representation.

The [projection and signed-Gram study](../../docs/research/projection_gram.md)
separates projection order from stored coordinates. Its six controls include
ordinary coordinate gcd, Gaussian normalization and an integral signed-Gram
frame that requires no Gaussian gcd. Large coprime complex factors test
representation costs with identical normalized path work; numerical output
size and temporary checker coordinates remain charged.

```sh
python research/spectral_precision/audit_gaussian_resources.py
python research/spectral_precision/audit_weighted_resources.py
python research/spectral_precision/audit_projection_resources.py
```

`benchmark_projection.py` intentionally regenerates the nine-case, three-run
comparison from committed sources. Earlier experiment source files remain
frozen for their independent hash checks. Plot reproduction uses the optional
`requirements-plot.txt` and `plot_projection_resources.py`; certificate
verification requires only the Python standard library.

The [selection-precision study](../../docs/research/selection_precision.md)
extends the comparison to irrational normalized edge lengths. Distinct-path
twofold certificates transfer runner-up lower bounds; gap tests can keep
the DP cost words small while selected numerical outputs still need large
integers. Five policies include a compact direct physical-edge control that
reuses its matrix. The 105-job ledger retains all 2,265 quota certificates,
ties, near ties and runtime regressions.

```sh
python research/spectral_precision/audit_selection_resources.py
```

`benchmark_selection.py` regenerates the seven-case, five-policy, three-run
comparison only after its 31-source closure and six supporting Lean modules
are committed. Their hashes and commit bind the saved measurement. The
independent admission checks the complete source closure, every path cover,
exact-selection status, interval, byte count and recorded resource counter.
