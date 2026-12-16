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
