"""Partition `OptimizationDynamics` into balanced DAG layers for incremental `.olean` caching."""

from __future__ import annotations

import argparse
import hashlib
import io
import re
import subprocess
import sys
import tarfile
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CORE_DIR = "OptimizationDynamics"
IMPORT_RE = re.compile(r"^(?:public\s+)?import\s+(OptimizationDynamics(?:\.[A-Za-z0-9_]+)*)", re.M)
LAYER_NAMES = ("L0-foundations", "L1-core", "L2-mid", "L3-upper", "L4-top")
LIB_ROOT = Path(".lake/build/lib/lean")
IR_ROOT = Path(".lake/build/ir")
CACHE_SCHEMA_VERSION = "layer-cache-v2"
ARTIFACT_SUFFIXES = (
    ".olean",
    ".olean.hash",
    ".olean.private",
    ".olean.private.hash",
    ".olean.server",
    ".olean.server.hash",
    ".ilean",
    ".ilean.hash",
    ".ir",
    ".ir.hash",
    ".ir.sig",
    ".ir.sig.hash",
    ".trace",
)
IR_ARTIFACT_SUFFIXES = (
    ".c",
    ".c.hash",
)


@dataclass(frozen=True)
class LayerPlan:
    """Topological assignment of every library module to a numbered layer."""

    modules_by_layer: dict[str, list[str]]
    layer_of: dict[str, str]
    imports_of: dict[str, list[str]]
    depth_of: dict[str, int]


def _module_name(rel_posix: str) -> str:
    return f"{CORE_DIR}.{rel_posix.removesuffix('.lean').replace('/', '.')}"


def _module_rel_path(module: str) -> Path:
    parts = module.split(".")
    return Path(*parts)


def compute_layers(root: Path) -> LayerPlan:
    """Compute the 5-layer cycle-free DAG partition from source imports."""
    src_dir = root / CORE_DIR
    if not src_dir.is_dir():
        raise ValueError(f"Missing library directory: {src_dir}")
    imports_of: dict[str, list[str]] = {}
    for path in sorted(src_dir.rglob("*.lean")):
        rel = path.relative_to(src_dir).as_posix()
        mod = _module_name(rel)
        text = path.read_text(encoding="utf-8")
        imports_of[mod] = [m.group(1) for m in IMPORT_RE.finditer(text)]
    if (root / f"{CORE_DIR}.lean").is_file():
        text = (root / f"{CORE_DIR}.lean").read_text(encoding="utf-8")
        imports_of[CORE_DIR] = [m.group(1) for m in IMPORT_RE.finditer(text)]

    depth_of: dict[str, int] = {}
    visiting: set[str] = set()

    def depth(mod: str) -> int:
        if mod in depth_of:
            return depth_of[mod]
        if mod in visiting:
            raise ValueError(f"Cyclic import involving {mod}")
        visiting.add(mod)
        deps = [d for d in imports_of.get(mod, ()) if d in imports_of]
        value = (max(depth(d) for d in deps) + 1) if deps else 0
        visiting.remove(mod)
        depth_of[mod] = value
        return value

    for mod in sorted(imports_of):
        depth(mod)

    layer_of: dict[str, str] = {}
    modules_by_layer: dict[str, list[str]] = {name: [] for name in LAYER_NAMES}
    for mod in sorted(imports_of):
        if mod.startswith((f"{CORE_DIR}.Meta.", f"{CORE_DIR}.Foundations.")):
            layer = "L0-foundations"
        elif mod in {CORE_DIR, f"{CORE_DIR}.All"}:
            layer = "L4-top"
        elif depth_of[mod] <= 2:
            layer = "L1-core"
        elif depth_of[mod] <= 5:
            layer = "L2-mid"
        elif depth_of[mod] <= 9:
            layer = "L3-upper"
        else:
            layer = "L4-top"
        layer_of[mod] = layer
        modules_by_layer[layer].append(mod)

    order = {name: idx for idx, name in enumerate(LAYER_NAMES)}
    for mod, deps in imports_of.items():
        src_idx = order[layer_of[mod]]
        for dep in deps:
            if dep in layer_of and order[layer_of[dep]] > src_idx:
                raise ValueError(
                    f"Backward layer edge: {mod} ({layer_of[mod]}) -> {dep} ({layer_of[dep]})"
                )
    return LayerPlan(
        modules_by_layer=modules_by_layer,
        layer_of=layer_of,
        imports_of=imports_of,
        depth_of=depth_of,
    )


def _file_sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while chunk := fh.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def layer_keys(root: Path, plan: LayerPlan) -> dict[str, str]:
    """Compute cumulative deterministic cache keys per layer (invalidated by upstream layers)."""
    base = hashlib.sha256()
    base.update(f"schema:{CACHE_SCHEMA_VERSION}\n".encode("ascii"))
    for config in ("lean-toolchain", "lake-manifest.json", "lakefile.lean"):
        p = root / config
        if p.is_file():
            base.update(config.encode("utf-8"))
            base.update(b"\0")
            base.update(_file_sha256(p).encode("ascii"))
            base.update(b"\n")
    prev = base.hexdigest()
    keys: dict[str, str] = {}
    for layer in LAYER_NAMES:
        h = hashlib.sha256()
        h.update(f"layer:{layer}\nprev:{prev}\n".encode("ascii"))
        for mod in plan.modules_by_layer[layer]:
            src = root / f"{_module_rel_path(mod).as_posix()}.lean"
            if src.is_file():
                h.update(f"{mod}:{_file_sha256(src)}\n".encode())
        prev = h.hexdigest()[:32]
        keys[layer] = prev
    return keys


def artifact_files(root: Path, plan: LayerPlan, layer: str) -> list[Path]:
    """List compiled library and C-IR artifacts (excluding transient `.setup.json`) for `layer`."""
    files: list[Path] = []
    lib_dir = root / LIB_ROOT
    ir_dir = root / IR_ROOT
    for mod in plan.modules_by_layer[layer]:
        rel = _module_rel_path(mod)
        lib_stem = lib_dir / rel
        for suffix in ARTIFACT_SUFFIXES:
            candidate = Path(f"{lib_stem}{suffix}")
            if candidate.is_file():
                files.append(candidate)
        ir_stem = ir_dir / rel
        for suffix in IR_ARTIFACT_SUFFIXES:
            candidate = Path(f"{ir_stem}{suffix}")
            if candidate.is_file():
                files.append(candidate)
    return files


def pack_layer(root: Path, plan: LayerPlan, layer: str, out_dir: Path) -> Path:
    """Pack a layer's compiled artifacts (preserving mtimes) into a deterministic `.tar.gz`."""
    out_dir.mkdir(parents=True, exist_ok=True)
    archive = out_dir / f"{layer}.tar.gz"
    files = artifact_files(root, plan, layer)
    with tarfile.open(archive, mode="w:gz", compresslevel=3) as tar:
        for path in sorted(files):
            rel = path.relative_to(root).as_posix()
            info = tar.gettarinfo(str(path), arcname=rel)
            with path.open("rb") as fh:
                tar.addfile(info, fh)
    print(
        f"Packed {layer}: {len(files)} files -> {archive} ({archive.stat().st_size / 1e6:.1f} MB)"
    )
    return archive


def unpack_layer(root: Path, layer: str, archive_dir: Path) -> int:
    """Restore a layer's compiled artifacts with preserved mtimes (safe relative paths only)."""
    archive = archive_dir / f"{layer}.tar.gz"
    if not archive.is_file():
        print(f"No archive for {layer} at {archive}; skipping unpack.")
        return 0
    count = 0
    allowed_prefixes = (LIB_ROOT.as_posix() + "/", IR_ROOT.as_posix() + "/")
    with tarfile.open(archive, mode="r:gz") as tar:
        for member in tar.getmembers():
            rel = Path(member.name)
            if rel.is_absolute() or ".." in rel.parts or not member.isfile():
                raise ValueError(f"Unsafe tar member in {archive}: {member.name}")
            if not member.name.startswith(allowed_prefixes):
                raise ValueError(
                    f"Unexpected tar member outside {LIB_ROOT} or {IR_ROOT}: {member.name}"
                )
            dest = root / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            extracted = tar.extractfile(member)
            if extracted is None:
                continue
            buf = io.BytesIO(extracted.read())
            dest.write_bytes(buf.getvalue())
            # Preserve mtime so Lake replays `.olean`/`.trace` cleanly.
            import os  # noqa: PLC0415

            os.utime(dest, (member.mtime, member.mtime))
            count += 1
    print(f"Unpacked {layer}: {count} files from {archive}")
    return count


def main(argv: list[str] | None = None) -> int:
    """CLI entry point for layer checks, keys, builds, and `.olean` cache packing."""
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)

    sub.add_parser("check", help="Validate the 5-layer DAG and print module counts.")
    key_p = sub.add_parser("key", help="Print the deterministic cache key for a layer.")
    key_p.add_argument("layer", choices=LAYER_NAMES)

    keys_p = sub.add_parser("keys", help="Print all layer keys in GITHUB_OUTPUT format.")
    keys_p.add_argument("--github-output", action="store_true")

    mods_p = sub.add_parser("modules", help="Print module names for a layer (one per line).")
    mods_p.add_argument("layer", choices=LAYER_NAMES)

    build_p = sub.add_parser("build", help="Run `lake build --wfail` on one layer.")
    build_p.add_argument("layer", choices=LAYER_NAMES)

    pack_p = sub.add_parser("pack", help="Pack a layer's compiled artifacts to a tarball.")
    pack_p.add_argument("layer", choices=LAYER_NAMES)
    pack_p.add_argument("dir", type=Path)

    unpack_p = sub.add_parser("unpack", help="Unpack a layer's compiled artifacts tarball.")
    unpack_p.add_argument("layer", choices=LAYER_NAMES)
    unpack_p.add_argument("dir", type=Path)

    args = parser.parse_args(argv)
    plan = compute_layers(ROOT)
    code = 0
    if args.command == "check":
        counts = ", ".join(f"{name}={len(plan.modules_by_layer[name])}" for name in LAYER_NAMES)
        print(f"Layer DAG OK ({len(plan.layer_of)} modules): {counts}")
    elif args.command == "key":
        print(layer_keys(ROOT, plan)[args.layer])
    elif args.command == "keys":
        for name, digest in layer_keys(ROOT, plan).items():
            fmt = (
                f"{name.replace('-', '_')}={digest}" if args.github_output else f"{name}: {digest}"
            )
            print(fmt)
    elif args.command == "modules":
        for mod in plan.modules_by_layer[args.layer]:
            print(mod)
    elif args.command == "build":
        code = subprocess.call(
            ["lake", "build", "--wfail", *plan.modules_by_layer[args.layer]], cwd=ROOT
        )
    elif args.command == "pack":
        pack_layer(ROOT, plan, args.layer, args.dir)
    elif args.command == "unpack":
        unpack_layer(ROOT, args.layer, args.dir)
    else:
        code = 1
    return code


if __name__ == "__main__":
    sys.exit(main())
