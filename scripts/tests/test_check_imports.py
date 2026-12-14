from pathlib import Path

from check_imports import ALL, CORE, EXAMPLES, layer_errors, write_or_check
from lean_headers import LEAN_HEADER


def test_all_coverage_includes_library_modules_outside_the_default_import(tmp_path: Path) -> None:
    (tmp_path / CORE).mkdir()
    core, helper, optional = (
        f"{CORE}.{name}" for name in ("VI.Basic", "Operator.Basic", "Game.Basic")
    )
    graph = {core: [helper], helper: [], optional: [core]}
    policy = {core: True, helper: False}
    assert write_or_check(tmp_path, graph, policy, write=True) == []
    root = (tmp_path / "OptimizationDynamics.lean").read_text()
    all_modules = (tmp_path / "OptimizationDynamics/All.lean").read_text()
    assert root.startswith(LEAN_HEADER) and core in root
    assert optional not in root
    assert all_modules.startswith(LEAN_HEADER) and optional in all_modules

    graph[f"{CORE}.Game.New"] = []
    assert write_or_check(tmp_path, graph, policy, write=False) == [
        "OptimizationDynamics/All.lean is out of date; run python scripts/check_imports.py --write"
    ]


def test_default_closure_cannot_pull_in_an_unreviewed_module() -> None:
    core, helper, internal = (f"{CORE}.{name}" for name in ("VI.Basic", "Operator.Basic", "Study"))
    graph = {core: [helper], helper: [internal], internal: []}
    assert layer_errors(graph, {core: True, helper: False}) == [
        f"Default import reaches unreviewed module {internal}"
    ]


def test_default_closure_excludes_opt_in_areas_even_with_reviewed_dependencies() -> None:
    foundation = f"{CORE}.VI.Basic"
    convergence = f"{CORE}.Convergence.MirrorProx.Ergodic"
    game = f"{CORE}.Game.Equilibrium"
    pde = f"{CORE}.PDE.HamiltonJacobi.HopfLax"
    graph = {foundation: [game, pde], convergence: [], game: [], pde: []}
    policy = {foundation: True, convergence: True, game: False, pde: False}
    assert layer_errors(graph, policy) == [
        f"Default import reaches opt-in module {name}" for name in (convergence, game, pde)
    ]


def test_layering_detects_example_and_umbrella_imports() -> None:
    core, example = f"{CORE}.Game.Basic", f"{EXAMPLES}.A"
    assert layer_errors({core: [example, ALL]}, {core: True}) == [
        f"{core} imports example {example}",
        f"{core} imports {ALL}; library modules need narrow imports",
    ]


def test_examples_belong_in_a_separate_library() -> None:
    core, example = f"{CORE}.Game.Basic", f"{CORE}.Examples.A"
    assert layer_errors({core: [], example: [core]}, {core: True}) == [
        f"Move {example} to {EXAMPLES}"
    ]


def test_topic_imports_are_reader_entry_points_and_analysis_has_no_reverse_imports() -> None:
    dynamics, application, analysis, topic = (
        f"{CORE}.{name}"
        for name in (
            "Dynamics.FixedPoint.Basic",
            "Game.Application",
            "Convergence.FixedPoint.Basic",
            "Monotone",
        )
    )
    graph = {dynamics: [topic], application: [analysis], analysis: [], topic: [analysis]}
    assert layer_errors(graph, {}) == [
        f"{dynamics} imports {topic}; library modules need narrow imports"
    ]
    graph[dynamics] = [application]
    assert layer_errors(graph, {}) == [f"{dynamics} depends on analysis module {analysis}"]
    graph[dynamics] = []
    graph[analysis] = [dynamics]
    assert layer_errors(graph, {}) == []
    foundation = f"{CORE}.VI.Basic"
    graph[foundation] = [dynamics]
    assert layer_errors(graph, {}) == [f"{foundation} depends on dynamics module {dynamics}"]

    interpolation = f"{CORE}.Complexity.Interpolation.Smooth"
    graph[foundation] = []
    graph[interpolation] = [application]
    graph[application] = [analysis]
    graph[analysis] = []
    assert layer_errors(graph, {}) == [f"{interpolation} depends on analysis module {analysis}"]


def test_mobius_game_definitions_and_full_import_have_separate_dependencies() -> None:
    game = f"{CORE}.Game.MobiusPricing"
    model = f"{game}.Basic"
    core = f"{game}.Core"
    flow = f"{CORE}.Dynamics.MobiusPricing.MetricFlow"
    pde = f"{CORE}.PDE.Viscosity.Strip"
    topic = f"{CORE}.GameDynamics"
    graph = {model: [], pde: [], flow: [pde], core: [model, flow], game: [core], topic: [core]}
    assert layer_errors(graph, {}) == []

    graph[model] = [pde]
    graph[topic] = [game]
    assert layer_errors(graph, {}) == [
        f"{model} depends on pde module {pde}",
        f"{topic} must use {core} to keep the full development opt-in",
    ]
