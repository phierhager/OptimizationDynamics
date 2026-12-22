from pathlib import Path

import pytest

import layer_build as lb


def _write_module(root: Path, rel: str, content: str) -> None:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")


def test_compute_layers_is_acyclic_and_separates_foundations(tmp_path: Path) -> None:
    _write_module(tmp_path, "OptimizationDynamics/Meta/Provenance.lean", "")
    _write_module(
        tmp_path,
        "OptimizationDynamics/Foundations/Base.lean",
        "import OptimizationDynamics.Meta.Provenance\n",
    )
    _write_module(
        tmp_path,
        "OptimizationDynamics/Core/Item.lean",
        "import OptimizationDynamics.Foundations.Base\n",
    )
    _write_module(
        tmp_path,
        "OptimizationDynamics/All.lean",
        "import OptimizationDynamics.Core.Item\n",
    )
    plan = lb.compute_layers(tmp_path)
    assert "OptimizationDynamics.Foundations.Base" in plan.modules_by_layer["L0-foundations"]
    assert "OptimizationDynamics.Meta.Provenance" in plan.modules_by_layer["L0-foundations"]
    assert "OptimizationDynamics.All" in plan.modules_by_layer["L4-top"]


def test_layer_keys_only_invalidate_downstream_layers(tmp_path: Path) -> None:
    _write_module(tmp_path, "lean-toolchain", "leanprover/lean4:v4.34.1\n")
    _write_module(tmp_path, "OptimizationDynamics/Foundations/Base.lean", "-- v1\n")
    _write_module(
        tmp_path,
        "OptimizationDynamics/All.lean",
        "import OptimizationDynamics.Foundations.Base\n-- top v1\n",
    )
    plan1 = lb.compute_layers(tmp_path)
    keys1 = lb.layer_keys(tmp_path, plan1)

    _write_module(
        tmp_path,
        "OptimizationDynamics/All.lean",
        "import OptimizationDynamics.Foundations.Base\n-- top v2\n",
    )
    plan2 = lb.compute_layers(tmp_path)
    keys2 = lb.layer_keys(tmp_path, plan2)
    assert keys1["L0-foundations"] == keys2["L0-foundations"]
    assert keys1["L4-top"] != keys2["L4-top"]


def test_pack_and_unpack_roundtrip_preserves_contents(tmp_path: Path) -> None:
    _write_module(tmp_path, "OptimizationDynamics/Foundations/Base.lean", "")
    olean = tmp_path / ".lake/build/lib/lean/OptimizationDynamics/Foundations/Base.olean"
    olean.parent.mkdir(parents=True, exist_ok=True)
    olean.write_bytes(b"fake-olean-bytes")
    c_file = tmp_path / ".lake/build/ir/OptimizationDynamics/Foundations/Base.c"
    c_file.parent.mkdir(parents=True, exist_ok=True)
    c_file.write_bytes(b"fake-c-bytes")
    c_hash = tmp_path / ".lake/build/ir/OptimizationDynamics/Foundations/Base.c.hash"
    c_hash.write_bytes(b"0123456789abcdef")
    setup_json = tmp_path / ".lake/build/ir/OptimizationDynamics/Foundations/Base.setup.json"
    setup_json.write_bytes(b"{}")
    plan = lb.compute_layers(tmp_path)
    archive_dir = tmp_path / "cache"
    lb.pack_layer(tmp_path, plan, "L0-foundations", archive_dir)
    olean.unlink()
    c_file.unlink()
    c_hash.unlink()
    restored = lb.unpack_layer(tmp_path, "L0-foundations", archive_dir)
    assert restored == 3
    assert olean.read_bytes() == b"fake-olean-bytes"
    assert c_file.read_bytes() == b"fake-c-bytes"
    assert c_hash.read_bytes() == b"0123456789abcdef"


def test_compute_layers_rejects_cycles(tmp_path: Path) -> None:
    _write_module(tmp_path, "OptimizationDynamics/A.lean", "import OptimizationDynamics.B\n")
    _write_module(tmp_path, "OptimizationDynamics/B.lean", "import OptimizationDynamics.A\n")
    with pytest.raises(ValueError, match="Cyclic import"):
        lb.compute_layers(tmp_path)
