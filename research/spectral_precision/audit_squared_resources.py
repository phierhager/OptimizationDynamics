"""Admit every versioned two-root proof and complete worker resource receipt."""

from __future__ import annotations

import argparse
import gzip
import json
from fractions import Fraction as Q
from pathlib import Path

from archived_sources import ARCHIVES
from audit_robust_resources import COHORT as EARLIER_COHORT
from audit_robust_resources import EXPECTED_SOURCES as EARLIER_SOURCES
from audit_robust_resources import FORMAL_FILES as EARLIER_FORMAL
from audit_robust_resources import POLICIES as EARLIER_POLICIES
from audit_robust_resources import ResourceStudy
from audit_robust_resources import audit_ledger as admit
from verify_precision import require

HERE = Path(__file__).resolve().parent
POLICIES = (*EARLIER_POLICIES, "squared-word", "squared-eight", "squared-zero", "squared-uniform")
EXPECTED_SOURCES = EARLIER_SOURCES | {
    "spectral_precision/squared_cases.py",
    "spectral_precision/benchmark_squared.py",
}
FORMAL_FILES = EARLIER_FORMAL | {
    "OptimizationDynamics/Complexity/Certificates/RadicalOrder.lean",
    "OptimizationDynamics/Complexity/Precision/RootIntervalOrder.lean",
}
COHORT = (
    *EARLIER_COHORT,
    (
        "integer-band-runners-H1024-n64",
        64,
        str(Q(1, 64 * ((1 << 1024) + 1))),
        "b38b25f3470a279f5ab7771cbe908b24d0bf9662529a340c36308a0c02bde626",
    ),
    (
        "integer-band-runners-H4096-n256",
        256,
        str(Q(1, 64 * ((1 << 4096) + 7))),
        "8aca22b717561c4ea4e1ad1f39c3aec48aceedc429d15159ce22c37ade07c69b",
    ),
)
STUDY = ResourceStudy(
    "squared-selection-resources-v1",
    POLICIES,
    frozenset(EXPECTED_SOURCES),
    frozenset(FORMAL_FILES),
    COHORT,
    ARCHIVES["squared-selection-resources-v1"][0],
)


def audit_ledger(ledger: dict, *, check_sources: bool = True) -> dict:
    """Check all eleven policies and the claimed one-solve near-tie certificates."""
    result = admit(ledger, check_sources=check_sources, study=STUDY)
    for index, height in ((8, 128), (10, 1024), (11, 4096)):
        row = ledger["measurements"][index]
        uniform = row["configurations"]["squared-uniform"]["proof"]
        require(
            uniform["audit"]["oracle_queries"] == 1
            and uniform["audit"]["decision_edge_bits"] == uniform["case"]["absolute_decision_bits"]
            and uniform["audit"]["exact_selection_quotas"] == row["receivers"] + 1,
            "single-pass absolute-precision exact-selection control changed",
        )
        require(
            uniform["audit"]["reused_numeric_edge_roots"] == 3
            and uniform["audit"]["numeric_edge_roots"] == 0
            and uniform["audit"]["verification_numeric_roots"] == 0,
            "single-pass control stopped reusing its checked output matrix",
        )
        for method, bits in (("squared-word", 0), ("squared-zero", 0), ("squared-eight", 8)):
            a = row["configurations"][method]["proof"]["audit"]
            require(
                a["oracle_queries"] == 1
                and a["decision_edge_bits"] == bits
                and a["exact_selection_quotas"] == row["receivers"] + 1
                and a["squared_comparisons"] == row["receivers"] // 2
                and a["squared_product_bits"] > 2 * height
                and a["class_pair_tests"] == 0,
                "two-root near-tie certificate or its complete integer charge changed",
            )
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "ledger",
        nargs="?",
        type=Path,
        default=HERE / "results" / "squared_selection_resources.json.gz",
    )
    args = parser.parse_args()
    print(
        json.dumps(
            audit_ledger(json.loads(gzip.decompress(args.ledger.read_bytes()))), sort_keys=True
        )
    )
