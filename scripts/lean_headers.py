"""Verify the SPDX header on every tracked Lean source file."""

from __future__ import annotations

import sys
from pathlib import Path
from subprocess import CalledProcessError

from public_snapshot import read_file, source_paths

LEAN_HEADER = """/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

"""

ROOT = Path(__file__).resolve().parent.parent


def main() -> int:
    """Report each Lean file missing the project's exact SPDX header."""
    header = LEAN_HEADER.encode("utf-8")
    try:
        paths = sorted(path for path in source_paths(ROOT) if path.endswith(".lean"))
        invalid = [path for path in paths if not read_file(ROOT, path).startswith(header)]
    except (OSError, ValueError, CalledProcessError) as error:
        print(f"Lean headers: {error}", file=sys.stderr)
        return 1
    if invalid:
        print(
            "\n".join(f"{path}: expected the project's SPDX header" for path in invalid),
            file=sys.stderr,
        )
        return 1
    print(f"Lean headers: verified Apache-2.0 SPDX notices on {len(paths)} files.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
