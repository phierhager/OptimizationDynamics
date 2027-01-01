"""Generate the Lean entry points and verify coverage and layering.

The default import uses the explicitly reviewed modules in `scripts/core-modules.txt`.
`OptimizationDynamics.All` imports every library module. Parse all import modifiers with Lean itself
so implementation dependencies are checked alongside public imports.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path
from typing import TypeAlias, cast

from lean_headers import LEAN_HEADER

ROOT = Path(__file__).resolve().parent.parent
CORE = "OptimizationDynamics"
ALL = f"{CORE}.All"
EXAMPLES = f"{CORE}Examples"
UMBRELLAS = frozenset({CORE, ALL})
TOPIC_IMPORTS = frozenset(
    f"{CORE}.{name}"
    for name in (
        "Complexity",
        "Control",
        "Monotone",
        "ConvexOptimization",
        "DistributedOptimization",
        "OnlineLearning",
        "GameDynamics",
        "StochasticApproximation",
    )
)
OPT_IN_AREAS = frozenset({"Convergence", "Game", "PDE"})
FOUNDATION_AREAS = frozenset(
    {
        "DecisionProcess",
        "Foundations",
        "Geometry",
        "Operator",
        "Oracle",
        "Probability",
        "Prox",
        "Sequences",
        "VI",
    }
)
ANALYSIS_AREAS = frozenset({"Convergence", "LowerBound"})
MOBIUS = f"{CORE}.Game.MobiusPricing"
FILES = {CORE: Path("OptimizationDynamics.lean"), ALL: Path("OptimizationDynamics/All.lean")}

Graph: TypeAlias = dict[str, list[str]]
CorePolicy: TypeAlias = dict[str, bool]


def scan_imports(root: Path) -> Graph:
    """Read the actual import headers, including private and meta imports."""
    result = subprocess.run(
        ["lean", "--run", "scripts/Imports.lean", str(root.resolve())],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    if result.returncode:
        raise ValueError(f"Could not read Lean import headers:\n{result.stdout}{result.stderr}")
    return cast(Graph, json.loads(result.stdout))


def read_policy(path: Path) -> CorePolicy:
    """Read exports and the explicit support modules they may depend on."""
    policy: CorePolicy = {}
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        words = line.split("#", 1)[0].split()
        if not words:
            continue
        if len(words) != 2 or words[0] not in {"export", "support"}:
            raise ValueError(f"{path}:{number}: expected 'export MODULE' or 'support MODULE'")
        role, suffix = words
        module = f"{CORE}.{suffix}"
        if (
            module in policy
            or module in UMBRELLAS | TOPIC_IMPORTS
            or suffix.split(".")[0] == "Examples"
        ):
            raise ValueError(f"{path}:{number}: invalid or duplicate core module {module}")
        policy[module] = role == "export"
    if not any(policy.values()):
        raise ValueError(f"{path}: the default import needs at least one export")
    return policy


def is_example(module: str) -> bool:
    """Recognize the examples umbrella and every module below it."""
    return module == EXAMPLES or module.startswith(f"{EXAMPLES}.")


def project_closure(graph: Graph, roots: list[str]) -> set[str]:
    """Return all project modules reachable from the roots."""
    pending = list(roots)
    reached: set[str] = set()
    while pending:
        module = pending.pop()
        if module in reached:
            continue
        if module not in graph:
            raise ValueError(f"Missing project module {module}")
        reached.add(module)
        pending.extend(
            dependency
            for dependency in graph[module]
            if dependency == CORE or dependency.startswith(f"{CORE}.")
        )
    return reached


def layer_errors(graph: Graph, policy: CorePolicy) -> list[str]:
    """Reject forbidden imports and require review for the whole default closure."""
    errors = []
    for module in sorted(graph.keys() - UMBRELLAS):
        if module.split(".")[:2] == [CORE, "Examples"]:
            errors.append(f"Move {module} to {EXAMPLES}")
        for dependency in graph[module]:
            if (
                dependency in UMBRELLAS | TOPIC_IMPORTS
                or dependency.split(".")[0] == "OptimizationDynamicsTest"
            ):
                errors.append(f"{module} imports {dependency}; library modules need narrow imports")
            elif is_example(dependency):
                errors.append(f"{module} imports example {dependency}")
            elif dependency.startswith(f"{CORE}.") and dependency not in graph:
                errors.append(f"{module} imports missing module {dependency}")
    if errors:
        return errors

    def area(module: str) -> str:
        return module.removeprefix(f"{CORE}.").partition(".")[0]

    for module in sorted(graph):
        foundation = area(module) in FOUNDATION_AREAS or module.startswith(
            f"{CORE}.Complexity.Interpolation."
        )
        forbidden_areas: frozenset[str] = frozenset()
        if foundation:
            forbidden_areas = ANALYSIS_AREAS | {"Dynamics"}
        elif area(module) == "Dynamics":
            forbidden_areas = ANALYSIS_AREAS
        elif area(module) == "PDE":
            forbidden_areas = ANALYSIS_AREAS | {"Game"}
        elif module.startswith(f"{MOBIUS}.") and module != f"{MOBIUS}.Core":
            forbidden_areas = ANALYSIS_AREAS | {"Dynamics", "PDE"}
        if forbidden_areas:
            closure = project_closure(graph, [module])
            source = next((name for name in sorted(closure) if area(name) in forbidden_areas), None)
            if source is not None:
                layer = "analysis" if area(source) in ANALYSIS_AREAS else area(source).lower()
                errors.append(f"{module} depends on {layer} module {source}")

    game_topic = f"{CORE}.GameDynamics"
    if game_topic in graph and MOBIUS in project_closure(graph, [game_topic]):
        errors.append(f"{game_topic} must use {MOBIUS}.Core to keep the full development opt-in")

    exports = [module for module, public in policy.items() if public]
    reached = project_closure(graph, exports)
    errors.extend(
        f"Default import reaches opt-in module {name}"
        for name in sorted(reached)
        if area(name) in OPT_IN_AREAS or name in TOPIC_IMPORTS
    )
    errors.extend(
        f"Default import reaches unreviewed module {name}"
        for name in sorted(reached - policy.keys())
    )
    errors.extend(f"Unused core policy entry {name}" for name in sorted(policy.keys() - reached))
    return errors


def render_root(modules: list[str], documentation: str) -> str:
    """Render a deterministic module-system umbrella."""
    module_line = "module  -- shake: keep-all --deprecated_module: ignore\n\n"
    imports = "".join(f"public import {module}\n" for module in sorted(modules))
    body = f"{LEAN_HEADER}{module_line}{imports}\n/-!\n{documentation}\n-/\n"
    lines = body.count("\n")
    if lines > 1500:
        limit = ((lines + 2 + 99) // 100) * 100
        body += f"\nset_option linter.style.longFile {limit}\n"
    return body


def write_or_check(root: Path, graph: Graph, policy: CorePolicy, *, write: bool) -> list[str]:
    """Check exact umbrella coverage or regenerate the two entry points."""
    expected = {
        CORE: render_root(
            [name for name, exported in policy.items() if exported],
            "# Optimization Dynamics\n\n"
            "The default API provides operator, variational inequality, and proximal foundations,\n"
            "along with the mirror descent and Mirror-Prox iterations.",
        ),
        ALL: render_root(
            sorted(graph.keys() - UMBRELLAS),
            "# Complete Optimization Dynamics library\n\n"
            "This import includes every reusable module, including the specialized convergence\n"
            "and application areas. For the default API, import `OptimizationDynamics`.",
        ),
    }
    errors = layer_errors(graph, policy)
    if errors:
        return errors
    for name, relative in FILES.items():
        path = root / relative
        if write:
            path.write_text(expected[name], encoding="utf-8")
        elif not path.is_file() or path.read_text(encoding="utf-8") != expected[name]:
            errors.append(f"{relative} is out of date; run python scripts/check_imports.py --write")
    return errors


def main(argv: list[str] | None = None) -> int:
    """Run the checked generator or emit the module list for `lake shake`."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="regenerate both umbrella modules")
    mode.add_argument("--list-modules", action="store_true", help="print library modules for Lake")
    args = parser.parse_args(argv)
    try:
        graph = scan_imports(ROOT)
        policy = read_policy(ROOT / "scripts/core-modules.txt")
        errors = write_or_check(ROOT, graph, policy, write=args.write)
    except (OSError, ValueError) as error:
        errors = [str(error)]
    if errors:
        print("\n".join(f"imports: {error}" for error in errors), file=sys.stderr)
        return 1
    modules = sorted(graph.keys() - UMBRELLAS)
    if args.list_modules:
        print("\n".join(modules))
    else:
        print(f"imports: {len(policy)} modules in the default closure; {len(modules)} in All.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
