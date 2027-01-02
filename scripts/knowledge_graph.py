"""Build the interactive mathematical knowledge graph from the compiled Lean environment.

`extract` runs `lake exe knowledgegraph`, which reads every declaration, its statement and its
proof from the elaborated environment (`scripts/KnowledgeGraph.lean`). `build` turns that export
into static, sharded web assets that the browser loads on demand:

* `meta.json`: clusters, modules, packages, curated topics, literature, legend and statistics;
* `nodes.bin`: positions, kinds, flags and importance of every declaration (typed arrays);
* `names.txt`: declaration names, one per line, in node order (search and labels);
* `edges/NNNN.bin`: dependencies and dependents of a block of nodes (LEB128 varints);
* `details/NNNN.json`: statements, hypotheses, docstrings, source, provenance and registry data.

Verified edges are exactly the constants used by the kernel-checked statement or proof. Inferred
conceptual relationships (documentation mentions, shared literature sources, namespace association)
are computed here, stored with their own edge kinds, and never reported as verified.
"""

from __future__ import annotations

import argparse
import json
import math
import re
import shutil
import subprocess
import sys
import tomllib
from array import array
from collections import Counter, defaultdict
from collections.abc import Iterable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from bibtex import parse as parse_bibliography
from graph_layout import TreeNode, oklch_hex, pack_tree, spiral
from project_metadata import MATHLIB_DOCS, lean_version, package_name
from public_snapshot import digest, read_file, source_paths
from result_publication import identifier, publication_for
from result_registry import load, readiness

Json = Any

ROOT = Path(__file__).resolve().parent.parent
CONFIG = "docs/knowledge_graph.toml"
OUTPUT = Path(".lake/knowledge-graph")
RAW = OUTPUT / "declarations.jsonl"
STAMP = OUTPUT / "extraction.json"
ASSETS = ("graph.js", "graph.css")
SCHEMA_VERSION = 1
EDGE_SHARD_BYTES = 192 * 1024
DETAIL_SHARD_BYTES = 384 * 1024
# Directory (below the data directory) of documentation quoted verbatim from dependencies.
UPSTREAM = "upstream"
KINDS = (
    "theorem",
    "definition",
    "abbrev",
    "instance",
    "structure",
    "class",
    "inductive",
    "axiom",
    "opaque",
    "other",
)
TYPE_KINDS = {"structure", "class", "inductive"}
# (identifier, legend label, formally verified)
EDGE_KINDS = (
    ("statement", "Used in the statement", True),
    ("proof", "Used in the proof or definition", True),
    ("mention", "Mentioned in the documentation", False),
    ("source", "Shares a literature source", False),
    ("namespace", "Stated in the namespace of", False),
)
STATEMENT, PROOF, MENTION, SOURCE, NAMESPACE = range(len(EDGE_KINDS))
FLAG_BITS = {
    "project": 1,
    "private": 2,
    "deprecated": 4,
    "main": 8,
    "registry": 16,
    "doi": 32,
    "cited": 64,
    "topic": 128,
}
MENTION_TOKEN = re.compile(r"`([^`\s]+)`")
IDENTIFIER = re.compile(r"[^\W\d][\w.'!?₀-₉ᵢ-ᵪ]*")
PRIVATE = re.compile(r"^_private(?:\.[^.]+)*?\.0\.")


@dataclass(frozen=True)
class Config:
    """Export scope and display settings from `docs/knowledge_graph.toml`."""

    roots: tuple[str, ...]
    includes: tuple[str, ...]
    excludes: tuple[str, ...]
    detail: tuple[str, ...]
    signatures: tuple[str, ...]
    project: str
    emphasis: float
    labels: dict[str, str]
    max_bytes: int

    def exporter_args(self) -> list[str]:
        """Command-line flags for `lake exe knowledgegraph`."""
        args: list[str] = []
        for flag, values in (
            ("--root", self.roots),
            ("--include", self.includes),
            ("--exclude", self.excludes),
            ("--detail", self.detail),
            ("--signatures", self.signatures),
        ):
            for value in values:
                args += [flag, value]
        return args


def load_config(root: Path) -> Config:
    """Read and validate the graph configuration."""
    data = tomllib.loads(read_file(root, CONFIG).decode())
    extraction, display = data["extraction"], data["display"]

    def names(key: str) -> tuple[str, ...]:
        values = extraction.get(key, [])
        if not isinstance(values, list) or not all(
            isinstance(v, str) and re.fullmatch(r"[A-Za-z_][\w.]*", v) for v in values
        ):
            raise ValueError(f"{CONFIG}: extraction.{key} must list Lean module prefixes")
        return tuple(values)

    config = Config(
        roots=names("roots"),
        includes=names("include"),
        excludes=names("exclude"),
        detail=names("detail"),
        signatures=names("signatures"),
        project=package_name(root),
        emphasis=float(display.get("project_emphasis", 1.0)),
        labels={str(k): str(v) for k, v in display.get("labels", {}).items()},
        max_bytes=int(data.get("publication", {}).get("max_megabytes", 700) * 1024**2),
    )
    if not config.roots or not config.includes:
        raise ValueError(f"{CONFIG}: roots and include must not be empty")
    if config.emphasis <= 0:
        raise ValueError(f"{CONFIG}: project_emphasis must be positive")
    return config


def under(prefixes: Iterable[str], name: str) -> bool:
    """Whether a dotted name lies under one of the prefixes."""
    return any(name == p or name.startswith(p + ".") for p in prefixes)


def inputs_fingerprint(root: Path) -> str:
    """Key the extraction cache by Lean sources, pins, exporter and configuration."""
    paths = {p for p in source_paths(root) if p.endswith(".lean")}
    paths.update({"lean-toolchain", "lake-manifest.json", "lakefile.lean", CONFIG})
    return digest(
        json.dumps({p: digest(read_file(root, p)) for p in sorted(paths)}, sort_keys=True).encode()
    )


def extract(root: Path, *, reuse: bool) -> Path:
    """Build the library and export its compiled declaration graph."""
    config = load_config(root)
    raw, stamp = root / RAW, root / STAMP
    key = inputs_fingerprint(root)
    reusable = reuse and raw.is_file() and stamp.is_file()
    if reusable and json.loads(stamp.read_text(encoding="utf-8")).get("inputs_sha256") == key:
        print("Reused the knowledge graph export of identical Lean inputs.")
        return raw
    targets = [f"+{module}" for module in config.roots]
    subprocess.run(["lake", "build", *targets, "knowledgegraph"], cwd=root, check=True)
    partial = raw.with_suffix(".partial")
    partial.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(
        ["lake", "exe", "knowledgegraph", "--out", str(partial), *config.exporter_args()],
        cwd=root,
        check=True,
    )
    partial.replace(raw)
    stamp.write_text(json.dumps({"inputs_sha256": key}, sort_keys=True), encoding="utf-8")
    return raw


@dataclass(slots=True)
class Declaration:
    """One exported declaration."""

    name: str
    kind: str
    module: str
    statement: list[str]
    proof: list[str]
    data: dict[str, Json]
    flags: int = 0
    node: int = -1

    @property
    def display(self) -> str:
        """The user-facing name (private prefixes removed)."""
        return PRIVATE.sub("", self.name)

    @property
    def line(self) -> int:
        """First source line (0 when unknown)."""
        ranges = self.data.get("r")
        return int(ranges[0]) if ranges else 0


def read_export(path: Path) -> list[Declaration]:
    """Parse the JSON-lines export and reject malformed or duplicate rows."""
    declarations: list[Declaration] = []
    seen: set[str] = set()
    with path.open(encoding="utf-8") as stream:
        for number, line in enumerate(stream, 1):
            row = json.loads(line)
            name, kind = row.pop("n"), row.pop("k")
            if name in seen or kind not in KINDS:
                raise ValueError(f"{path}:{number}: duplicate or unknown declaration {name}")
            seen.add(name)
            declarations.append(
                Declaration(name, kind, row.pop("m"), row.pop("t"), row.pop("v"), row)
            )
    if not declarations:
        raise ValueError(f"{path}: the export is empty")
    for declaration in declarations:
        for dependency in (*declaration.statement, *declaration.proof):
            if dependency not in seen:
                raise ValueError(f"{declaration.name} depends on a non-node {dependency}")
    return declarations


@dataclass(frozen=True)
class Package:
    """A Lake package providing source files, pinned to an immutable revision."""

    name: str
    directory: Path
    url: str | None
    rev: str | None

    def github(self) -> str | None:
        """`owner/repo` for GitHub-hosted packages."""
        if not self.url:
            return None
        match = re.fullmatch(r"https://github\.com/([\w.-]+/[\w.-]+?)(?:\.git)?/?", self.url)
        return match[1] if match else None

    def describe(self) -> Json:
        """Public metadata, including immutable source URL prefixes."""
        repository = self.github()
        return {
            "name": self.name,
            "url": self.url,
            "rev": self.rev,
            "blob": f"https://github.com/{repository}/blob/{self.rev}/" if repository else None,
            "raw": (
                f"https://raw.githubusercontent.com/{repository}/{self.rev}/"
                if repository
                else None
            ),
        }


def packages(root: Path, repository: str, revision: str | None) -> list[Package]:
    """Return the project and its pinned dependencies from the Lake manifest."""
    manifest = json.loads(read_file(root, "lake-manifest.json"))
    found = [Package(package_name(root), root, f"https://github.com/{repository}", revision)]
    directory = root / manifest.get("packagesDir", ".lake/packages")
    for package in manifest["packages"]:
        name = package["name"].strip("«»")
        path = directory / name
        if package.get("subDir"):
            path /= package["subDir"]
        found.append(Package(name, path, package.get("url"), package.get("rev")))
    return found


def locate_modules(modules: Iterable[str], available: list[Package]) -> dict[str, int]:
    """Map each module to the package that contains its source file."""
    located: dict[str, int] = {}
    by_root: dict[str, int] = {}
    for module in sorted(modules):
        relative = module.replace(".", "/") + ".lean"
        top = module.split(".")[0]
        candidates = [by_root[top]] if top in by_root else range(len(available))
        for index in candidates:
            if (available[index].directory / relative).is_file():
                located[module] = by_root[top] = index
                break
        else:
            for index, package in enumerate(available):
                if (package.directory / relative).is_file():
                    located[module] = index
                    break
            else:
                raise ValueError(f"No package provides the source of {module}")
    return located


def label(name: str, labels: dict[str, str]) -> str:
    """Return a readable label for a cluster or module."""
    if name in labels:
        return labels[name]
    last = name.rsplit(".", 1)[-1]
    words = re.findall(r"[A-Z]+(?=[A-Z][a-z]|\d|$)|[A-Z]?[a-z]+|[A-Z]+|\d+", last) or [last]
    # Names built on acronyms or single letters (`NNReal`, `CStarAlgebra`) read best unchanged.
    if len(words) == 1 or any(word.isupper() for word in words):
        return last
    first, *rest = words
    return " ".join([first, *(word.lower() for word in rest)])


@dataclass
class Clusters:
    """The module hierarchy with its layout."""

    root: TreeNode
    directories: dict[str, TreeNode] = field(default_factory=dict)
    leaves: dict[str, TreeNode] = field(default_factory=dict)


def module_tree(counts: dict[str, int], weights: dict[str, float]) -> Clusters:
    """Directories become clusters and modules become leaves."""
    clusters = Clusters(TreeNode(""))
    clusters.directories[""] = clusters.root

    def directory(name: str) -> TreeNode:
        if name in clusters.directories:
            return clusters.directories[name]
        parent = directory(name.rsplit(".", 1)[0] if "." in name else "")
        node = TreeNode(name, parent)
        parent.children.append(node)
        clusters.directories[name] = node
        return node

    for index, module in enumerate(sorted(counts)):
        parent = directory(module.rsplit(".", 1)[0] if "." in module else module)
        leaf = TreeNode(module, parent, weight=weights[module], module=index)
        parent.children.append(leaf)
        clusters.leaves[module] = leaf
    return clusters


def ancestors(node: TreeNode) -> list[TreeNode]:
    """Return the node and its ancestors, root last."""
    chain = []
    current: TreeNode | None = node
    while current is not None:
        chain.append(current)
        current = current.parent
    return chain


def sibling_affinity(
    clusters: Clusters, module_pairs: Counter[tuple[str, str]]
) -> dict[tuple[int, int], float]:
    """Aggregate module-level dependency counts to the siblings below each common ancestor."""
    affinity: defaultdict[tuple[int, int], float] = defaultdict(float)
    chains = {name: ancestors(leaf) for name, leaf in clusters.leaves.items()}
    for (first, second), count in module_pairs.items():
        a, b = chains[first], chains[second]
        depth = 1
        while depth <= min(len(a), len(b)) and a[-depth] is b[-depth]:
            depth += 1
        if depth > min(len(a), len(b)):
            continue
        left, right = a[-depth], b[-depth]
        weight = math.log1p(count)
        affinity[id(left), id(right)] += weight
        affinity[id(right), id(left)] += weight
    return dict(affinity)


def resolve_mention(token: str, owner: str, names: dict[str, int]) -> int | None:
    """Resolve a backticked documentation token as Lean would inside the owner's namespaces."""
    token = token.strip("[](),.;:")
    if not IDENTIFIER.fullmatch(token):
        return None
    parts = owner.split(".")[:-1]
    for depth in range(len(parts), -1, -1):
        candidate = ".".join([*parts[:depth], token])
        if candidate in names:
            return names[candidate]
    return None


def varint(value: int, out: bytearray) -> None:
    """Append an unsigned LEB128 integer."""
    while value >= 0x80:
        out.append((value & 0x7F) | 0x80)
        value >>= 7
    out.append(value)


def encode_adjacency(entries: array[int], out: bytearray) -> None:
    """Delta-encode `target * 8 + kind` entries, sorted by target."""
    values = sorted(set(entries))
    varint(len(values), out)
    previous = 0
    for value in values:
        target, kind = divmod(value, 8)
        varint(((target - previous) << 3) | kind, out)
        previous = target


def bibliography(root: Path) -> dict[str, Json]:
    """Public metadata of every literature source."""
    sources = {}
    for entry in parse_bibliography(read_file(root, "docs/references.bib").decode()):
        sources[entry.key] = {
            "title": entry.title(),
            "authors": entry.short_author(),
            "year": entry.fields.get("year", ""),
            "url": entry.link() or "",
        }
    return sources


def registry_records(root: Path) -> dict[str, Json]:
    """Permanent result IDs, versions, DOIs and citation files indexed by Lean declaration."""
    catalogue = load(root, "catalogue")
    publications = load(root, "publications")
    keys = set(bibliography(root))
    by_declaration: dict[str, Json] = {}
    for record in catalogue["results"]:
        revision = record["revisions"][-1]
        published = [
            (p, rev)
            for rev in record["revisions"]
            if (p := publication_for(publications, record, rev)) is not None
        ]
        entry: Json = {
            "id": record["id"],
            "urn": identifier(record, revision),
            "version": revision["version"],
            "title": revision["title"],
            "statement": revision["statement"],
            "assumptions": revision["assumptions"],
            "lifecycle": record["lifecycle"],
            "status": revision["proof"]["status"],
            "confidence": revision["novelty"].get("confidence", "unassessed"),
            "introduced": record["introduced"]["date"],
            "proof_commit": revision["proof"]["commit"],
            "page": f"registry/{record['id']}/v{revision['version']}.html",
        }
        if not readiness(revision, keys):
            entry["bib"] = f"registry/{record['id']}/v{revision['version']}.bib"
        if published:
            publication, rev = published[-1]
            entry["doi"] = publication["doi"]
            entry["doi_version"] = rev["version"]
            entry["concept_doi"] = publication.get("concept_doi")
            entry["record_url"] = publication.get("record_url")
        for name in {record["current_declaration"], *record["bindings"]}:
            if name:
                by_declaration[name] = (
                    entry
                    if name == record["current_declaration"]
                    else {**entry, "historical": True}
                )
    return by_declaration


def git_revision(root: Path) -> str | None:
    """Return the checked-out commit, if any."""
    try:
        return subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=root, text=True, stderr=subprocess.DEVNULL
        ).strip()
    except (OSError, subprocess.CalledProcessError):
        return None


class ShardWriter:
    """Write consecutive per-node records into files of bounded size.

    Binary shards are concatenations; JSON shards are arrays. `starts` lists the first node of
    every shard and `paths` its file, so that the viewer can locate a node by binary search. A
    change of `group` always starts a new shard in the group's directory.
    """

    def __init__(self, output: Path, suffix: str, budget: int) -> None:
        """Start an empty shard sequence below `output`."""
        self.output, self.suffix, self.budget = output, suffix, budget
        self.starts: list[int] = []
        self.paths: list[str] = []
        self.parts: list[bytes] = []
        self.size = 0
        self.group = ""

    def add(self, node: int, record: bytes, group: str) -> None:
        """Append the record of the next node."""
        if not self.parts or self.size + len(record) > self.budget or group != self.group:
            self.flush()
            self.group = group
            self.starts.append(node)
            self.paths.append(f"{group}/{len(self.starts) - 1:04d}{self.suffix}")
        self.parts.append(record)
        self.size += len(record)

    def flush(self) -> None:
        """Write the current shard."""
        if not self.parts:
            return
        path = self.output / self.paths[-1]
        path.parent.mkdir(parents=True, exist_ok=True)
        if self.suffix == ".json":
            path.write_bytes(b"[" + b",".join(self.parts) + b"]")
        else:
            path.write_bytes(b"".join(self.parts))
        self.parts, self.size = [], 0

    def close(self) -> None:
        """Write the last shard."""
        self.flush()


@dataclass
class Layout:
    """Declarations in node order, their positions, and the module and cluster tables."""

    ordered: list[Declaration]
    positions: list[tuple[float, float]]
    module_rows: list[Json]
    module_of_node: array[int]
    cluster_rows: list[Json] = field(default_factory=list)
    domain_of: dict[int, int] = field(default_factory=dict)


def place(declarations: list[Declaration], config: Config, located: dict[str, int]) -> Layout:
    """Pack the module hierarchy and place each module's declarations on a sunflower spiral."""
    by_module: defaultdict[str, list[Declaration]] = defaultdict(list)
    for declaration in declarations:
        by_module[declaration.module].append(declaration)
    counts = {module: len(items) for module, items in by_module.items()}
    weights = {
        module: count * (config.emphasis if under([config.project], module) else 1.0)
        for module, count in counts.items()
    }
    home = {d.name: d.module for d in declarations}
    module_pairs: Counter[tuple[str, str]] = Counter()
    for declaration in declarations:
        for dependency in declaration.statement + declaration.proof:
            if home[dependency] != declaration.module:
                module_pairs[declaration.module, home[dependency]] += 1
    clusters = module_tree(counts, weights)
    affinity = sibling_affinity(clusters, module_pairs)
    pack_tree(clusters.root, lambda a, b: affinity.get((id(a), id(b)), 0.0))

    # Types first, then definitions, then theorems, each in source order.
    kind_order = {"structure": 0, "class": 1, "inductive": 2, "theorem": 4}
    ordered: list[Declaration] = []
    positions: list[tuple[float, float]] = []
    module_rows: list[Json] = []
    module_of_node: array[int] = array("I")
    for leaf in clusters.root.walk():
        if not leaf.is_leaf:
            continue
        items = sorted(
            by_module[leaf.name], key=lambda d: (kind_order.get(d.kind, 3), d.line, d.name)
        )
        scale = math.sqrt(leaf.weight / len(items))
        circle = leaf.circle
        module_of_node.extend([len(module_rows)] * len(items))
        module_rows.append(
            [
                leaf.name,
                len(ordered),
                len(items),
                round(circle.x, 2),
                round(circle.y, 2),
                round(circle.r, 2),
                located[leaf.name],
            ]
        )
        for declaration, (x, y) in zip(items, spiral(len(items)), strict=True):
            declaration.node = len(ordered)
            ordered.append(declaration)
            positions.append((circle.x + x * scale, circle.y + y * scale))
    layout = Layout(ordered, positions, module_rows, module_of_node)
    colour_clusters(clusters, config, layout)
    return layout


def colour_clusters(clusters: Clusters, config: Config, layout: Layout) -> None:
    """Describe the directories of the packing and colour them by top-level domain.

    The hue of a domain follows its angle around its package, so neighbouring domains get
    neighbouring hues; the project's domains are vivid and mathlib's are muted.
    """
    directories = [node for node in clusters.root.walk() if not node.is_leaf]
    ids = {id(node): i for i, node in enumerate(directories)}
    rows: list[Json] = []
    for node in directories:
        rows.append(
            {
                "name": node.name,
                "label": label(node.name, config.labels) if node.name else "",
                "parent": ids[id(node.parent)] if node.parent else -1,
                "depth": len(ancestors(node)) - 1,
                "x": round(node.circle.x, 2),
                "y": round(node.circle.y, 2),
                "r": round(node.circle.r, 2),
            }
        )
    domain_depth = 3  # the root, a package, then its top-level domains
    domain_of: dict[int, int] = {}
    for node in directories:
        chain = ancestors(node)
        if node.name:
            domain = chain[-domain_depth] if len(chain) >= domain_depth else chain[0]
            domain_of[ids[id(node)]] = ids[id(domain)]
        if len(chain) == domain_depth:
            assert node.parent is not None
            centre = node.parent.circle
            angle = math.degrees(math.atan2(node.circle.y - centre.y, node.circle.x - centre.x))
            rows[ids[id(node)]]["color"] = (
                oklch_hex(0.58, 0.13, (angle * 0.6 + 160) % 360)
                if under([config.project], node.name)
                else oklch_hex(0.70, 0.075, angle % 360)
            )
    for row_id, row in enumerate(rows):
        if "color" not in row:
            row["color"] = rows[domain_of.get(row_id, row_id)].get("color") or (
                oklch_hex(0.58, 0.13, 175)
                if under([config.project], row["name"])
                else oklch_hex(0.72, 0.03, 80)
            )
    for module in layout.module_rows:
        parent = clusters.leaves[module[0]].parent
        assert parent is not None
        module.append(ids[id(parent)])
    layout.cluster_rows = rows
    layout.domain_of = domain_of


def curated_topics(project_meta: Json, layout: Layout, names: dict[str, int]) -> list[Json]:
    """Resolve the curated reading paths of `docs/project.toml` and flag their members."""
    topics = []
    for topic in project_meta.get("topics", []):
        members = [names[name] for name in topic["declarations"] if name in names]
        for member in members:
            layout.ordered[member].flags |= FLAG_BITS["topic"]
        topics.append(
            {
                "id": topic["id"],
                "title": topic["title"],
                "summary": topic["summary"],
                "group": topic.get("group", ""),
                "nodes": members,
                "missing": [name for name in topic["declarations"] if name not in names],
            }
        )
    return topics


def mark(declarations: list[Declaration], config: Config, records: dict[str, Json]) -> None:
    """Set the display flags of every declaration."""
    for declaration in declarations:
        data = declaration.data
        bits = declaration.flags
        if under(config.detail, declaration.module):
            bits |= FLAG_BITS["project"]
        for key, flag in (("p", "private"), ("dep", "deprecated"), ("main", "main")):
            if data.get(key):
                bits |= FLAG_BITS[flag]
        if (data.get("prov") or {}).get("kind") == "cite":
            bits |= FLAG_BITS["cited"]
        if record := records.get(declaration.name):
            bits |= FLAG_BITS["registry"]
            if record.get("doi"):
                bits |= FLAG_BITS["doi"]
        declaration.flags = bits


class Edges:
    """Adjacency lists in both directions; each entry is `(other node << 3) | edge kind`."""

    def __init__(self, count: int) -> None:
        """Start with no edges between `count` nodes."""
        self.outgoing = [array("Q") for _ in range(count)]
        self.incoming = [array("Q") for _ in range(count)]
        self.counts = [0] * len(EDGE_KINDS)
        self.indegree = [0] * count
        self.related: set[tuple[int, int]] = set()

    def _connect(self, source: int, target: int, kind: int) -> None:
        self.outgoing[source].append(target * 8 + kind)
        self.incoming[target].append(source * 8 + kind)
        self.counts[kind] += 1

    def verified(self, source: int, target: int, kind: int) -> None:
        """Record a dependency of the kernel-checked statement or proof."""
        self._connect(source, target, kind)
        self.related.add((source, target))
        self.indegree[target] += 1

    def inferred(self, source: int, target: int, kind: int) -> None:
        """Record a conceptual relationship, unless the pair is already related either way."""
        if source == target or {(source, target), (target, source)} & self.related:
            return
        self.related.add((source, target))
        self._connect(source, target, kind)


def connect(ordered: list[Declaration], names: dict[str, int]) -> Edges:
    """Add the verified dependencies, then the inferred relationships that add information."""
    edges = Edges(len(ordered))
    for declaration in ordered:
        for kind, dependencies in ((STATEMENT, declaration.statement), (PROOF, declaration.proof)):
            for dependency in dependencies:
                edges.verified(declaration.node, names[dependency], kind)
    display_names = {d.display: d.node for d in ordered}
    owners = (*TYPE_KINDS, "definition", "abbrev")
    for declaration in ordered:
        for token in MENTION_TOKEN.findall(declaration.data.get("doc", "")):
            mentioned = resolve_mention(token, declaration.display, display_names)
            if mentioned is not None:
                edges.inferred(declaration.node, mentioned, MENTION)
        namespace = declaration.display.rpartition(".")[0]
        owner = display_names.get(namespace)
        if owner is not None and ordered[owner].kind in owners:
            edges.inferred(declaration.node, owner, NAMESPACE)
    cited: defaultdict[str, list[int]] = defaultdict(list)
    for declaration in ordered:
        provenance = declaration.data.get("prov") or {}
        if provenance.get("kind") == "cite" and provenance.get("key"):
            cited[provenance["key"]].append(declaration.node)
    for members in cited.values():
        # A star around the most central result keeps large sources linear in size.
        hub = max(
            members,
            key=lambda n: (ordered[n].flags & FLAG_BITS["main"], edges.indegree[n], -n),
        )
        for member in members:
            edges.inferred(member, hub, SOURCE)
    return edges


def domain_routes(layout: Layout, edges: Edges, project: str, limit: int = 240) -> list[Json]:
    """Rank the verified dependency flows between top-level domains, for the overview."""
    domain_of_module = [layout.domain_of.get(row[7], row[7]) for row in layout.module_rows]
    domains = [domain_of_module[module] for module in layout.module_of_node]
    routes: Counter[tuple[int, int]] = Counter()
    for source, entries in enumerate(edges.outgoing):
        for entry in entries:
            target, kind = divmod(entry, 8)
            if kind <= PROOF and domains[source] != domains[target]:
                routes[domains[source], domains[target]] += 1
    project_domains = {
        i for i, row in enumerate(layout.cluster_rows) if under([project], row["name"])
    }
    ranked = [pair for pair, _ in routes.most_common()]
    strongest = ranked[:limit]
    from_project = [pair for pair in ranked if pair[0] in project_domains][:limit]
    return [[a, b, routes[a, b]] for a, b in dict.fromkeys(strongest + from_project)]


def write_nodes(output: Path, layout: Layout, edges: Edges) -> int:
    """Write `nodes.bin` and `names.txt`; return the byte width of module indices."""
    xs = array("f", (x for x, _ in layout.positions))
    ys = array("f", (y for _, y in layout.positions))
    module_column = array("H" if len(layout.module_rows) <= 0xFFFF else "I", layout.module_of_node)
    if sys.byteorder != "little":
        for column in (xs, ys, module_column):
            column.byteswap()
    ordered = layout.ordered
    with (output / "nodes.bin").open("wb") as stream:
        stream.write(xs.tobytes())
        stream.write(ys.tobytes())
        stream.write(module_column.tobytes())
        stream.write(bytes(KINDS.index(d.kind) for d in ordered))
        stream.write(bytes(d.flags for d in ordered))
        stream.write(bytes(min(255, round(math.log2(1 + n) * 18)) for n in edges.indegree))
    (output / "names.txt").write_text("".join(d.display + "\n" for d in ordered), encoding="utf-8")
    return module_column.itemsize


DETAIL_KEYS = ("doc", "sig", "hyp", "concl", "r", "ax", "tax")


class SourceFiles:
    """Lean source lines of the library's modules, read once per module."""

    def __init__(self, available: list[Package], located: dict[str, int]) -> None:
        """Read modules of `available` packages, as located by `locate_modules`."""
        self.available = available
        self.located = located
        self.lines: dict[str, list[str]] = {}

    def excerpt(self, module: str, first: int, last: int) -> str:
        """Lines `first` to `last` (inclusive, from 1) of the module's source file."""
        if module not in self.lines:
            directory = self.available[self.located[module]].directory
            path = directory / (module.replace(".", "/") + ".lean")
            self.lines[module] = path.read_text(encoding="utf-8").splitlines()
        return "\n".join(self.lines[module][first - 1 : last])


def write_shards(
    output: Path,
    layout: Layout,
    edges: Edges,
    records: dict[str, Json],
    sources: SourceFiles,
) -> tuple[ShardWriter, ShardWriter, set[str]]:
    """Write the edge and detail shards; return both writers and the cited source keys."""
    cited: set[str] = set()
    edge_shards = ShardWriter(output, ".bin", EDGE_SHARD_BYTES)
    detail_shards = ShardWriter(output, ".json", DETAIL_SHARD_BYTES)
    for node, declaration in enumerate(layout.ordered):
        adjacency = bytearray()
        encode_adjacency(edges.outgoing[node], adjacency)
        encode_adjacency(edges.incoming[node], adjacency)
        edge_shards.add(node, bytes(adjacency), "edges")
        data = declaration.data
        detail: Json = {key: data[key] for key in DETAIL_KEYS if data.get(key)}
        if declaration.name != declaration.display:
            detail["lean"] = declaration.name
        if provenance := data.get("prov"):
            detail["prov"] = {k: v for k, v in provenance.items() if k != "decl"}
            if provenance.get("key"):
                cited.add(provenance["key"])
        if record := records.get(declaration.name):
            detail["reg"] = record
        project = bool(declaration.flags & FLAG_BITS["project"])
        if project and data.get("r"):
            detail["src"] = sources.excerpt(declaration.module, *data["r"])
        # Verbatim third-party documentation is kept apart from the library's own records.
        detail_shards.add(
            node,
            json.dumps(detail, ensure_ascii=False, separators=(",", ":")).encode(),
            "details" if project else UPSTREAM,
        )
    edge_shards.close()
    detail_shards.close()
    return edge_shards, detail_shards, cited


def build(
    root: Path,
    raw: Path,
    output: Path,
    *,
    site: bool = False,
    revision: str | None = None,
) -> Json:
    """Write the graph data directory and return its metadata.

    In `site` mode the viewer links to the academic site's API reference and theorem registry,
    which are generated next to the graph by `scripts/build_site.py`.
    """
    if output.exists():
        raise ValueError(f"Choose a fresh graph output directory: {output}")
    config = load_config(root)
    project_meta = tomllib.loads(read_file(root, "docs/project.toml").decode())
    project = project_meta["project"]
    revision = revision or git_revision(root)
    declarations = read_export(raw)
    available = packages(root, project["repository"], revision)
    located = locate_modules({d.module for d in declarations}, available)

    layout = place(declarations, config, located)
    names = {d.name: d.node for d in layout.ordered}
    records = registry_records(root)
    missing = [
        name
        for name, record in records.items()
        if record["lifecycle"] == "active" and not record.get("historical") and name not in names
    ]
    if missing:
        raise ValueError(f"Registry results missing from the graph: {sorted(missing)[:10]}")
    topics = curated_topics(project_meta, layout, names)
    mark(layout.ordered, config, records)
    edges = connect(layout.ordered, names)

    output.mkdir(parents=True)
    module_index_bytes = write_nodes(output, layout, edges)
    edge_shards, detail_shards, cited = write_shards(
        output, layout, edges, records, SourceFiles(available, located)
    )
    sources = bibliography(root)
    meta: Json = {
        "schema_version": SCHEMA_VERSION,
        "title": project["title"],
        "repository": project["repository"],
        "source_commit": revision,
        "lean": lean_version(root),
        "project": config.project,
        "count": len(layout.ordered),
        "edge_shards": edge_shards.starts,
        "edge_paths": edge_shards.paths,
        "detail_shards": detail_shards.starts,
        "detail_paths": detail_shards.paths,
        "module_index_bytes": module_index_bytes,
        "kinds": list(KINDS),
        "edge_kinds": [
            {"id": key, "label": text, "verified": verified, "count": edges.counts[i]}
            for i, (key, text, verified) in enumerate(EDGE_KINDS)
        ],
        "flags": FLAG_BITS,
        "packages": [package.describe() for package in available],
        "modules": layout.module_rows,
        "module_columns": ["name", "first", "count", "x", "y", "r", "package", "cluster"],
        "clusters": layout.cluster_rows,
        "routes": domain_routes(layout, edges, config.project),
        "topics": topics,
        "sources": {key: sources[key] for key in sorted(cited) if key in sources},
        "docs": {
            "project": "api/" if site else None,
            "registry": "" if site else None,
            "external": MATHLIB_DOCS,
        },
    }
    (output / "meta.json").write_text(
        json.dumps(meta, ensure_ascii=False, separators=(",", ":")), encoding="utf-8"
    )
    size = sum(path.stat().st_size for path in output.rglob("*") if path.is_file())
    if size > config.max_bytes:
        raise ValueError(
            f"The graph data takes {size / 1024**2:.0f} MB, above max_megabytes in {CONFIG}"
        )
    return meta


def install_assets(root: Path, output: Path) -> None:
    """Copy the viewer's script and stylesheet next to the data."""
    for name in ASSETS:
        shutil.copyfile(root / "site/graph" / name, output / name)


def page_body(base: str = "graph/") -> str:
    """Return the viewer markup; `base` locates the assets and the `data` directory."""
    return (
        f'<div class="kg" id="kg" data-base="{base}">'
        '<div class="kg-stage"><canvas class="kg-canvas" aria-label="Knowledge graph map. '
        'Use search to find declarations; the selected declaration is described in the panel."'
        ' role="img"></canvas><canvas class="kg-labels" aria-hidden="true"></canvas>'
        '<div class="kg-status" role="status" aria-live="polite">Loading the knowledge graph…'
        "</div></div>"
        '<aside class="kg-side" aria-label="Search and filters"></aside>'
        '<section class="kg-panel" aria-label="Selected declaration" hidden></section>'
        "</div>"
        "<noscript><p>The knowledge graph needs JavaScript and WebGL.</p></noscript>"
    )


def site_section(root: Path, raw: Path, site: Path, revision: str | None) -> str:
    """Write `graph/` into a staged academic site and return the body of `graph.html`."""
    build(root, raw, site / "graph" / "data", site=True, revision=revision)
    install_assets(root, site / "graph")
    return page_body("graph/") + '<script src="graph/graph.js" defer></script>'


def standalone(root: Path, raw: Path, output: Path) -> None:
    """Write a self-contained preview (no site navigation or registry links)."""
    build(root, raw, output / "data")
    install_assets(root, output)
    (output / "index.html").write_text(
        '<!doctype html>\n<html lang="en"><head><meta charset="utf-8">'
        '<meta name="viewport" content="width=device-width, initial-scale=1">'
        "<title>Knowledge graph preview</title>"
        '<link rel="stylesheet" href="graph.css"></head><body class="kg-standalone">'
        f'{page_body("")}<script src="graph.js" defer></script></body></html>\n',
        encoding="utf-8",
    )


def summary(meta: Json) -> str:
    """Markdown statistics for CI job summaries."""
    lines = [
        "### Knowledge graph",
        f"{meta['count']:,} declarations in {len(meta['modules']):,} modules "
        f"(snapshot {meta['source_commit'] or 'local'})",
        "",
    ]
    for kind in meta["edge_kinds"]:
        status = "verified" if kind["verified"] else "inferred"
        lines.append(f"- {kind['label']}: {kind['count']:,} ({status})")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    """Command-line interface."""
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("cache-key", help="fingerprint of the extraction inputs")
    run = commands.add_parser("extract", help="build the library and export the Lean graph")
    run.add_argument("--reuse", action="store_true", help="keep an export of identical inputs")
    preview = commands.add_parser("preview", help="write a standalone viewer for local review")
    preview.add_argument("output", type=Path)
    preview.add_argument("--input", type=Path, default=ROOT / RAW)
    report = commands.add_parser("summary", help="Markdown statistics of a built graph")
    report.add_argument("data", type=Path)
    args = parser.parse_args(argv)
    try:
        if args.command == "cache-key":
            print(inputs_fingerprint(ROOT))
        elif args.command == "extract":
            extract(ROOT, reuse=args.reuse)
        elif args.command == "summary":
            print(summary(json.loads((args.data / "meta.json").read_text(encoding="utf-8"))))
        else:
            standalone(ROOT, args.input.resolve(), args.output.resolve())
            print(f"Wrote the knowledge graph preview to {args.output}")
    except (OSError, KeyError, ValueError, subprocess.CalledProcessError) as error:
        print(f"Knowledge graph: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
