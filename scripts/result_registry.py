"""Maintain permanent, reviewed mathematical result identities independently of papers."""

from __future__ import annotations

import argparse
import copy
import datetime as dt
import gzip
import hashlib
import json
import os
import re
import subprocess
import sys
import time
import tomllib
import urllib.error
import urllib.request
import uuid
from collections.abc import Callable
from pathlib import Path
from typing import IO, Any, TypeVar, cast
from urllib.parse import urlsplit

from bibtex import parse
from public_snapshot import read_file

ROOT = Path(__file__).resolve().parent.parent
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SCOPES = ("novelty", "attribution")
Json = dict[str, Any]


def canonical(value: object) -> bytes:
    """Encode a reproducible UTF-8 JSON value for fingerprints and review subjects."""
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()


def digest(value: object) -> str:
    """Hash canonical JSON, with no dependence on object key order."""
    return hashlib.sha256(canonical(value)).hexdigest()


def write_json(path: Path, value: object) -> None:
    """Write human-reviewable, deterministic JSON."""
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def write_catalogue(root: Path, catalogue: Json) -> None:
    """Write the catalogue as deterministic gzip-compressed JSON under GitHub's size limit."""
    raw = (json.dumps(catalogue, indent=2, ensure_ascii=False) + "\n").encode("utf-8")
    target = root / "registry/catalogue.json.gz"
    target.parent.mkdir(parents=True, exist_ok=True)
    with (
        target.open("wb") as stream,
        gzip.GzipFile(filename="", mode="wb", fileobj=stream, mtime=0, compresslevel=6) as gz,
    ):
        gz.write(raw)
    legacy = root / "registry/catalogue.json"
    if legacy.exists():
        legacy.unlink()


def git_show_catalogue(root: Path, ref: str) -> Json | None:
    """Read a committed catalogue from either JSON or gzip-compressed JSON."""
    plain = subprocess.run(
        ["git", "show", f"{ref}:registry/catalogue.json"],
        cwd=root,
        capture_output=True,
        check=False,
    )
    if plain.returncode == 0:
        return cast(Json, json.loads(plain.stdout.decode("utf-8")))
    compressed = subprocess.run(
        ["git", "show", f"{ref}:registry/catalogue.json.gz"],
        cwd=root,
        capture_output=True,
        check=False,
    )
    if compressed.returncode == 0:
        return cast(Json, json.loads(gzip.decompress(compressed.stdout).decode("utf-8")))
    return None


def schema_check(value: object, schema: Json, location: str = "$") -> None:
    """Validate the JSON Schema subset used by this registry, rejecting unknown fields."""
    if "anyOf" in schema:
        for choice in schema["anyOf"]:
            try:
                schema_check(value, choice, location)
            except ValueError:
                continue
            return
        raise ValueError(f"{location}: does not match any permitted schema")
    if "enum" in schema and not any(
        type(value) is type(item) and value == item for item in schema["enum"]
    ):
        raise ValueError(f"{location}: expected one of {schema['enum']}")
    kind = schema.get("type")
    types = {"object": dict, "array": list, "string": str, "integer": int, "null": type(None)}
    if kind and (not isinstance(value, types[kind]) or (kind == "integer" and type(value) is bool)):
        raise ValueError(f"{location}: expected {kind}")
    if isinstance(value, dict):
        missing = set(schema.get("required", [])) - value.keys()
        extra = value.keys() - schema.get("properties", {}).keys()
        if missing or (extra and schema.get("additionalProperties") is False):
            raise ValueError(f"{location}: missing {sorted(missing)}, unknown {sorted(extra)}")
        for key, item in value.items():
            if key in schema.get("properties", {}):
                schema_check(item, schema["properties"][key], f"{location}.{key}")
    elif isinstance(value, list):
        for index, item in enumerate(value):
            schema_check(item, schema["items"], f"{location}[{index}]")
    elif isinstance(value, str):
        if len(value.strip()) < schema.get("minLength", 0):
            raise ValueError(f"{location}: must not be blank")
        if "pattern" in schema and not re.fullmatch(schema["pattern"], value):
            raise ValueError(f"{location}: invalid format")
        if schema.get("format") == "date":
            date = dt.date.fromisoformat(value)
            if date.isoformat() != value or date > dt.datetime.now(dt.UTC).date():
                raise ValueError(f"{location}: expected a real, nonfuture ISO date")
    elif type(value) is int and value < schema.get("minimum", value):
        raise ValueError(f"{location}: below minimum")


def load(root: Path, name: str) -> Json:
    """Read and validate a registry document against its published schema."""

    def unique_keys(pairs: list[tuple[str, Any]]) -> Json:
        result: Json = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"Duplicate JSON key {key!r} in {name}")
            result[key] = value
        return result

    if name == "catalogue" and not (root / "registry/catalogue.json").exists():
        raw = gzip.decompress(read_file(root, "registry/catalogue.json.gz"))
    else:
        raw = read_file(root, f"registry/{name}.json")
    data = json.loads(raw, object_pairs_hook=unique_keys)
    schema = json.loads(read_file(root, f"registry/schemas/{name}.schema.json"))
    schema_check(data, schema, name)
    return cast(Json, data)


def git(root: Path, *args: str) -> str:
    """Run Git with argument boundaries preserved."""
    return subprocess.check_output(["git", *args], cwd=root, text=True).strip()


def commit_file(root: Path, commit: str, path: str) -> bytes:
    """Read immutable Git bytes, rejecting path traversal via the shared path validator."""
    if not re.fullmatch(r"OptimizationDynamics/[A-Za-z0-9_/]+\.lean", path):
        raise ValueError(f"Invalid immutable source path {path!r}")
    return subprocess.check_output(["git", "show", f"{commit}:{path}"], cwd=root)


def commit_date(root: Path, commit: str) -> str:
    """Use the public commit's committer date, without asserting mathematical priority."""
    return (
        dt.datetime.fromisoformat(git(root, "show", "-s", "--format=%cI", commit))
        .astimezone(dt.UTC)
        .date()
        .isoformat()
    )


_JSON_OBJ_TOKEN_RE = re.compile(rb'["\\{}]')
_JSON_ARR_TOKEN_RE = re.compile(rb'["\\\[\]]')
_JSON_STR_TOKEN_RE = re.compile(rb'["\\]')


class _JsonByteReader:
    """Incrementally scan top-level JSON fields/arrays from a binary stream with bounded RAM."""

    def __init__(self, stream: IO[bytes], chunk_size: int = 8 * 1024 * 1024) -> None:
        self._stream = stream
        self._chunk_size = chunk_size
        self._buf = b""
        self._pos = 0
        self._eof = False

    def _fill(self) -> bool:
        if self._pos < len(self._buf):
            return True
        if self._eof:
            return False
        data = self._stream.read(self._chunk_size)
        if not data:
            self._eof = True
            return False
        self._buf = data
        self._pos = 0
        return True

    def seek_byte(self, target: int) -> None:
        """Advance past any preamble bytes until the target byte is reached."""
        while self._fill():
            idx = self._buf.find(target, self._pos)
            if idx != -1:
                self._pos = idx
                return
            self._pos = len(self._buf)
        raise ValueError(f"Expected byte {chr(target)!r} in JSON stream")

    def skip_ws(self) -> None:
        while self._fill():
            while self._pos < len(self._buf) and self._buf[self._pos] in b" \t\r\n":
                self._pos += 1
            if self._pos < len(self._buf):
                return

    def peek_byte(self) -> int:
        self.skip_ws()
        if not self._fill():
            raise ValueError("Unexpected end of JSON stream")
        return self._buf[self._pos]

    def expect_byte(self, target: int) -> None:
        ch = self.peek_byte()
        if ch != target:
            raise ValueError(f"Expected {chr(target)!r}, got {chr(ch)!r}")
        self._pos += 1

    def read_delimited(self, open_b: int, close_b: int, *, only_str: bool = False) -> bytes:
        """Read one balanced JSON value (string, object, or array) into bytes."""
        self.expect_byte(open_b)
        parts: list[bytes] = [bytes([open_b])]
        if only_str:
            escape = False
            while self._fill():
                start = self._pos
                if escape:
                    escape = False
                    self._pos += 1
                    parts.append(self._buf[start : self._pos])
                    continue
                m = _JSON_STR_TOKEN_RE.search(self._buf, self._pos)
                if not m:
                    parts.append(self._buf[start:])
                    self._pos = len(self._buf)
                    continue
                tok = m.group(0)
                self._pos = m.start() + 1
                parts.append(self._buf[start : self._pos])
                if tok == b"\\":
                    escape = True
                else:
                    return b"".join(parts)
            raise ValueError("Unterminated JSON string in stream")
        depth = 1
        in_str = False
        escape = False
        token_re = _JSON_OBJ_TOKEN_RE if open_b == ord("{") else _JSON_ARR_TOKEN_RE
        while self._fill():
            start = self._pos
            if in_str:
                if escape:
                    escape = False
                    self._pos += 1
                    parts.append(self._buf[start : self._pos])
                    continue
                m = _JSON_STR_TOKEN_RE.search(self._buf, self._pos)
                if not m:
                    parts.append(self._buf[start:])
                    self._pos = len(self._buf)
                    continue
                tok = m.group(0)
                self._pos = m.start() + 1
                parts.append(self._buf[start : self._pos])
                if tok == b"\\":
                    escape = True
                else:
                    in_str = False
                continue
            m = token_re.search(self._buf, self._pos)
            if not m:
                parts.append(self._buf[start:])
                self._pos = len(self._buf)
                continue
            tok = m.group(0)
            self._pos = m.start() + 1
            parts.append(self._buf[start : self._pos])
            if tok == b'"':
                in_str = True
            elif tok[0] == open_b:
                depth += 1
            elif tok[0] == close_b:
                depth -= 1
                if depth == 0:
                    return b"".join(parts)
        raise ValueError("Unterminated JSON container in stream")

    def read_scalar(self) -> object:
        ch = self.peek_byte()
        if ch == ord('"'):
            return json.loads(self.read_delimited(ord('"'), ord('"'), only_str=True))
        if ch == ord("{"):
            return json.loads(self.read_delimited(ord("{"), ord("}")))
        if ch == ord("["):
            return json.loads(self.read_delimited(ord("["), ord("]")))
        parts: list[bytes] = []
        while self._fill():
            start = self._pos
            while self._pos < len(self._buf) and self._buf[self._pos] not in b",}] \t\r\n":
                self._pos += 1
            parts.append(self._buf[start : self._pos])
            if self._pos < len(self._buf):
                return json.loads(b"".join(parts))
        return json.loads(b"".join(parts))


def parse_results_stream(stream: IO[bytes], toolchain: str) -> tuple[Json, dict[str, Json]]:
    """Stream `lake exe results` JSON, hashing expressions and graph payloads per element."""
    reader = _JsonByteReader(stream)
    reader.seek_byte(ord("{"))
    reader.expect_byte(ord("{"))
    data: Json = {}
    results: list[Json] = []
    graph: dict[str, Json] = {}
    while True:
        ch = reader.peek_byte()
        if ch == ord("}"):
            reader.expect_byte(ord("}"))
            break
        key = cast(str, json.loads(reader.read_delimited(ord('"'), ord('"'), only_str=True)))
        reader.expect_byte(ord(":"))
        if key == "results":
            if data.get("format") != "lean-expr-v1":
                raise ValueError("Unsupported Lean statement representation")
            reader.expect_byte(ord("["))
            while True:
                item_ch = reader.peek_byte()
                if item_ch == ord("]"):
                    reader.expect_byte(ord("]"))
                    break
                row = cast(Json, json.loads(reader.read_delimited(ord("{"), ord("}"))))
                row["statement_fingerprint"] = digest(
                    {
                        "algorithm": data["format"],
                        "toolchain": toolchain,
                        "expression": row.pop("expression"),
                    }
                )
                results.append(row)
                sep = reader.peek_byte()
                if sep == ord(","):
                    reader.expect_byte(ord(","))
                elif sep != ord("]"):
                    raise ValueError(f"Expected ',' or ']' in results, got {chr(sep)!r}")
        elif key == "semantic_graph":
            reader.expect_byte(ord("["))
            while True:
                item_ch = reader.peek_byte()
                if item_ch == ord("]"):
                    reader.expect_byte(ord("]"))
                    break
                node = cast(Json, json.loads(reader.read_delimited(ord("{"), ord("}"))))
                graph[node["decl"]] = {
                    "fingerprint": digest(node["payload"]),
                    "dependencies": node["dependencies"],
                }
                sep = reader.peek_byte()
                if sep == ord(","):
                    reader.expect_byte(ord(","))
                elif sep != ord("]"):
                    raise ValueError(f"Expected ',' or ']' in semantic_graph, got {chr(sep)!r}")
        else:
            data[key] = reader.read_scalar()
        sep = reader.peek_byte()
        if sep == ord(","):
            reader.expect_byte(ord(","))
        elif sep != ord("}"):
            raise ValueError(f"Expected ',' or '}}' at top level, got {chr(sep)!r}")
    if data.get("format") != "lean-expr-v1":
        raise ValueError("Unsupported Lean statement representation")
    data["results"] = results
    return data, graph


def extract(root: Path) -> Json:
    """Build and axiom-audit actual Lean modules before extracting their elaborated types."""
    protected = [
        "OptimizationDynamics",
        "OptimizationDynamics.lean",
        "lean-toolchain",
        "lake-manifest.json",
        "lakefile.lean",
    ]
    if git(root, "diff", "HEAD", "--", *protected) or git(
        root, "ls-files", "--others", "--exclude-standard", "--", *protected
    ):
        raise ValueError("Commit mathematical sources and pinned dependencies before extraction")
    for command in (
        ["lake", "build", "--wfail", "+OptimizationDynamics.All", "audit", "results"],
        ["lake", "exe", "audit"],
    ):
        subprocess.run(command, cwd=root, check=True, stdout=sys.stderr)
    pins = dependency_pins(root)
    toolchain = read_file(root, "lean-toolchain").decode().strip()
    proc = subprocess.Popen(["lake", "exe", "results"], cwd=root, stdout=subprocess.PIPE)
    assert proc.stdout is not None
    try:
        data, graph = parse_results_stream(proc.stdout, toolchain)
    finally:
        proc.stdout.close()
        ret = proc.wait()
    if ret != 0:
        raise subprocess.CalledProcessError(ret, ["lake", "exe", "results"])
    data["commit"] = git(root, "rev-parse", "HEAD")
    data["toolchain"] = toolchain
    titles = tomllib.loads(read_file(root, "docs/literature_names.toml").decode())["results"]
    if data["toolchain"] != f"leanprover/lean4:v{data['lean_version']}":
        raise ValueError("Extractor runtime does not match the pinned Lean toolchain")
    for row in data["results"]:
        row["title"] = titles.get(row["decl"], row["decl"].split(".")[-1].replace("_", " "))
        if set(row["axioms"]) - STANDARD_AXIOMS:
            raise ValueError(f"Forbidden axioms in {row['decl']}")
        row["path"] = row["module"].replace(".", "/") + ".lean"
        row["source_sha256"] = hashlib.sha256(read_file(root, row["path"])).hexdigest()
        row["axioms"] = sorted(row["axioms"])
        row.update(semantic_signature(row, graph, pins))
    return data


def dependency_pins(root: Path) -> list[Json]:
    """Verify clean dependency source trees and retain their exact immutable Git revisions."""
    manifest = json.loads(read_file(root, "lake-manifest.json"))
    pins = []
    for package in manifest["packages"]:
        name = package["name"].removeprefix("«").removesuffix("»")
        if package["type"] != "git" or not re.fullmatch(r"[A-Za-z0-9_-]+", name):
            raise ValueError("Result verification requires pinned Git dependencies")
        checkout = root / ".lake/packages" / name
        if git(checkout, "rev-parse", "HEAD") != package["rev"] or git(
            checkout, "status", "--porcelain"
        ):
            raise ValueError(f"Dependency {name} is dirty or differs from its manifest pin")
        pins.append({"package": name, "url": package["url"], "commit": package["rev"]})
    return sorted(pins, key=lambda pin: pin["package"])


def semantic_signature(row: Json, nodes: dict[str, Json], pins: list[Json]) -> Json:
    """Fingerprint reachable definition bodies, reduction rules and pinned upstream semantics."""
    pending = [name for name in row["type_constants"] if name in nodes]
    visited: set[str] = set()
    while pending:
        name = pending.pop()
        if name in visited:
            continue
        visited.add(name)
        if name not in nodes:
            raise ValueError(f"Incomplete statement dependency graph: {name}")
        pending.extend(nodes[name]["dependencies"])
    dependencies = [
        {"decl": name, "fingerprint": nodes[name]["fingerprint"]} for name in sorted(visited)
    ]
    payload = {
        "algorithm": "lean-semantic-v1",
        "type": row["statement_fingerprint"],
        "definitions": dependencies,
        "upstream_pins": pins,
    }
    return {
        "semantic_algorithm": "lean-semantic-v1",
        "semantic_fingerprint": digest(payload),
        "semantic_dependencies": dependencies,
        "dependency_pins": pins,
    }


def lean_declaration_code(source: str) -> str:
    """Mask nested Lean comments and string literals while retaining source line positions."""
    code = list(source)
    cursor = 0
    while cursor < len(source):
        end = cursor
        if source.startswith("/-", cursor):
            end, depth = cursor + 2, 1
            while end < len(source) and depth:
                if source.startswith("/-", end):
                    depth += 1
                    end += 2
                elif source.startswith("-/", end):
                    depth -= 1
                    end += 2
                else:
                    end += 1
        elif source.startswith("--", cursor):
            end = source.find("\n", cursor)
            if end == -1:
                end = len(source)
        elif source[cursor] == "r" and (raw := re.match(r'r(\#*)"', source[cursor:])):
            delimiter = '"' + raw[1]
            closing = source.find(delimiter, cursor + raw.end())
            end = len(source) if closing == -1 else closing + len(delimiter)
        elif source[cursor] == "'" and (
            char := re.match(
                r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'", source[cursor:]
            )
        ):
            end = cursor + char.end()
        elif source[cursor] == '"':
            end = cursor + 1
            while end < len(source):
                if source[end] == "\\":
                    end += 2
                elif source[end] == '"':
                    end += 1
                    break
                else:
                    end += 1
        else:
            cursor += 1
            continue
        for index in range(cursor, min(end, len(source))):
            if source[index] != "\n":
                code[index] = " "
        cursor = end
    return "".join(code)


def introduction(root: Path, row: Json) -> Json:
    """Locate the first matching declaration token in the public defining path's history."""
    source = lean_declaration_code(read_file(root, row["path"]).decode())
    section = "\n".join(source.splitlines()[row["line"] - 1 : row["end_line"]])
    declaration = re.search(r"\b(?:theorem|lemma|instance)\s+([^\s({:]+)", section)
    if not declaration:
        raise ValueError(f"Cannot identify source declaration token for {row['decl']}")
    token = declaration[1]
    result = code_introduction(root, row["path"], token, git(root, "rev-parse", "HEAD"))
    result["scope"] = "first-matching-declaration-in-public-path-history"
    return result


def code_introduction(root: Path, path: str, token: str, anchor: str) -> Json:
    """Find the first matching code token in one immutable public-path history snapshot."""
    pattern = re.compile(r"\b(?:theorem|lemma|instance)\s+" + re.escape(token) + r"(?=[\s({:])")
    history = git(root, "log", "--reverse", "--format=%H", anchor, "--", path)
    for commit in history.splitlines():
        exists = subprocess.run(
            ["git", "cat-file", "-e", f"{commit}:{path}"],
            cwd=root,
            capture_output=True,
            check=False,
        )
        if exists.returncode:
            continue  # Deletions in the anchored path history contain no declaration.
        if pattern.search(lean_declaration_code(commit_file(root, commit, path).decode())):
            return {
                "commit": commit,
                "date": commit_date(root, commit),
                "path": path,
                "declaration_token": token,
                "scope": "first-matching-code-declaration-in-public-path-history",
            }
    raise ValueError(f"Anchored history contains no matching code declaration: {token}")


def proof_declaration_token(root: Path, proof: Json) -> str:
    """Locate a named code declaration inside an immutable, hash-bound proof source range."""
    source = commit_file(root, proof["commit"], proof["path"])
    if hashlib.sha256(source).hexdigest() != proof["source_sha256"]:
        raise ValueError("Source evidence proof hash differs from immutable Git bytes")
    if not 1 <= proof["line"] <= proof["end_line"] <= len(source.splitlines()):
        raise ValueError("Source evidence has an invalid proof range")
    code = lean_declaration_code(source.decode()).splitlines()
    section = "\n".join(code[proof["line"] - 1 : proof["end_line"]])
    declaration = re.search(r"\b(?:theorem|lemma|instance)\s+([^\s({:]+)", section)
    if not declaration:
        raise ValueError("Immutable proof range contains no named code declaration")
    return declaration[1]


def source_evidence_addendum(root: Path, record: Json) -> Json:
    """Prepare an automated source audit from the original immutable proof and current history."""
    proof = record["revisions"][0]["proof"]
    anchor = git(root, "rev-parse", "HEAD")
    token = proof_declaration_token(root, proof)
    return {
        "result_id": record["id"],
        "proof_revision": 1,
        "original_introduction": copy.deepcopy(record["introduced"]),
        "proof": copy.deepcopy(proof),
        "history_commit": anchor,
        "audited_introduction": code_introduction(root, proof["path"], token, anchor),
        "audited_on": dt.datetime.now(dt.UTC).date().isoformat(),
        "method": "lean-code-source-audit-v1",
    }


def load_source_evidence(root: Path) -> Json:
    """Read optional source-locator addenda without changing historical result records."""
    path = root / "registry/source-evidence.json"
    if path.exists() or path.is_symlink():
        return load(root, "source-evidence")
    return {"schema_version": 1, "addenda": []}


def validate_source_evidence(root: Path, catalogue: Json, ledger: Json) -> None:
    """Check code tokens, immutable proof bindings and an explicitly anchored Git history."""
    if canonical(ledger) == canonical({"schema_version": 1, "addenda": []}):
        return
    schema = json.loads(read_file(root, "registry/schemas/source-evidence.schema.json"))
    schema_check(ledger, schema, "source-evidence")
    records = {record["id"]: record for record in catalogue["results"]}
    seen: set[tuple[str, int]] = set()
    for entry in ledger["addenda"]:
        rid, version = entry["result_id"], entry["proof_revision"]
        if rid not in records or (rid, version) in seen:
            raise ValueError("Unknown result or duplicate/conflicting source evidence")
        seen.add((rid, version))
        record = records[rid]
        proof = record["revisions"][version - 1]["proof"]
        if entry["original_introduction"] != record["introduced"] or entry["proof"] != proof:
            raise ValueError(f"{rid}: source evidence differs from the immutable record or proof")
        audited = entry["audited_introduction"]
        if audited["path"] != proof["path"] or audited["path"] != record["introduced"]["path"]:
            raise ValueError(f"{rid}: source evidence changes the original public defining path")
        code_token = proof_declaration_token(root, proof)
        if code_token != audited["declaration_token"]:
            raise ValueError(f"{rid}: audited token is not the declaration in the immutable proof")
        token = code_token.removeprefix("_root_.")
        if proof["declaration"] not in record["bindings"] or not (
            proof["declaration"] == token or proof["declaration"].endswith("." + token)
        ):
            raise ValueError(
                f"{rid}: audited token does not match the retained declaration binding"
            )
        anchor = entry["history_commit"]
        for commit in (proof["commit"], audited["commit"]):
            ancestor = subprocess.run(
                ["git", "merge-base", "--is-ancestor", commit, anchor],
                cwd=root,
                capture_output=True,
                check=False,
            )
            if ancestor.returncode:
                raise ValueError(f"{rid}: source evidence is outside its anchored Git history")
        if entry["audited_on"] < max(commit_date(root, anchor), commit_date(root, proof["commit"])):
            raise ValueError(f"{rid}: source evidence audit predates its immutable evidence")
        if commit_date(root, audited["commit"]) != audited["date"]:
            raise ValueError(f"{rid}: audited introduction date differs from its Git commit")
        expected = code_introduction(root, proof["path"], code_token, anchor)
        if audited != expected:
            raise ValueError(f"{rid}: audited introduction is not the first code occurrence")


def preserve_source_evidence(previous: Json, current: Json) -> None:
    """Keep source-locator audits append-only, including their order and exact contents."""
    old = previous["addenda"]
    if current["addenda"][: len(old)] != old:
        raise ValueError("Source-evidence history was removed, reordered or rewritten")


def revision(row: Json, evidence: Json, version: int, previous: Json | None = None) -> Json:
    """Create a new immutable statement revision with approvals initially pending."""
    meta = (
        copy.deepcopy(previous)
        if previous
        else {
            "title": row.get("title", row["decl"].split(".")[-1].replace("_", " ")),
            "statement": row["docstring"],
            "assumptions": [],
            "authors": [],
            "classification": "unassessed",
            "novelty": {"assessment": "", "literature": [], "searches": [], "limitations": ""},
        }
    )
    meta.pop("metadata_origin", None)
    if (
        previous
        and "parameters" in row
        and (
            previous["statement_fingerprint"] != row["statement_fingerprint"]
            or previous.get("semantic_fingerprint") != row.get("semantic_fingerprint")
        )
    ):
        meta["statement"] = row["docstring"] or row.get("conclusion", row["formal_statement"])
        meta["assumptions"] = []
        meta["classification"] = "unassessed"
        meta["novelty"] = {"assessment": "", "literature": [], "searches": [], "limitations": ""}
        meta.pop("readable_metadata", None)
    meta.update(
        {
            "version": version,
            "formal_statement": row["formal_statement"],
            "statement_fingerprint": row["statement_fingerprint"],
            "fingerprint_algorithm": evidence["format"],
            "proof": {
                "commit": evidence["commit"],
                "path": row["path"],
                "line": row["line"],
                "end_line": row["end_line"],
                "source_sha256": row["source_sha256"],
                "declaration": row["decl"],
                "toolchain": evidence["toolchain"],
                "axioms": row["axioms"],
                "status": "kernel-checked",
            },
            "provenance": {
                key: row.get(key, "") for key in ("kind", "key", "locator", "relation", "note")
            },
        }
    )
    for key in (
        "semantic_algorithm",
        "semantic_fingerprint",
        "semantic_dependencies",
        "dependency_pins",
    ):
        if key in row:
            meta[key] = row[key]
    return meta


def sync(root: Path, catalogue: Json, evidence: Json, *, revisions: bool = False) -> int:
    """Allocate permanent identities once; only explicitly append changed statement revisions."""
    records = {name: record for record in catalogue["results"] for name in record["bindings"]}
    added = 0
    for row in sorted(evidence["results"], key=lambda entry: entry["decl"]):
        record = records.get(row["decl"])
        if record is None:
            first = introduction(root, row)
            identifier = uuid.uuid5(
                uuid.NAMESPACE_URL, f"{catalogue['repository']}:{first['commit']}:{row['decl']}"
            )
            record = {
                "id": f"ODR-{identifier.hex}",
                "introduced": first,
                "current_declaration": row["decl"],
                "bindings": [row["decl"]],
                "lifecycle": "active",
                "replacement_id": None,
                "withdrawal_reason": "",
                "revisions": [revision(row, evidence, 1)],
            }
            catalogue["results"].append(record)
            added += 1
        elif record["current_declaration"] != row["decl"]:
            continue  # Historical/deprecated aliases retain their existing identity.
        elif record["revisions"][-1]["statement_fingerprint"] != row[
            "statement_fingerprint"
        ] or record["revisions"][-1].get("semantic_fingerprint") != row.get("semantic_fingerprint"):
            if not revisions:
                raise ValueError(
                    f"Statement changed for {record['id']}; review and use sync --revise"
                )
            previous = record["revisions"][-1]
            record["revisions"].append(revision(row, evidence, previous["version"] + 1, previous))
    existing_reviews = load(root, "reviews")["reviews"]
    published = load(root, "publications")["publications"]
    live = {row["decl"]: row for row in evidence["results"]}
    for record in catalogue["results"]:
        rev = record["revisions"][-1]
        frozen = any(
            p["result_id"] == record["id"] and p["version"] == rev["version"] for p in published
        ) or any(
            r["result_id"] == record["id"]
            and r["version"] == rev["version"]
            and r["subject_sha256"] == subject(record, rev)
            for r in existing_reviews
        )
        if not frozen and (row := live.get(record["current_declaration"])) is not None:
            prepare_metadata(catalogue["repository"], rev, row)
    catalogue["results"].sort(key=lambda record: record["id"])
    return added


def prepare_metadata(repository: str, rev: Json, row: Json) -> None:
    """Prepare readable automated research leads without inferring novelty or authors."""
    generated_candidate = (
        not rev["authors"] and rev.get("readable_metadata", {}).get("source") == "automated"
    )
    if (not rev["assumptions"] or generated_candidate) and "parameters" in row:
        rev["assumptions"] = [
            f"{item['role'].capitalize()} {item['name']}: {item['type']}"
            for item in row["parameters"]
        ] or [
            "No additional quantified parameters or hypotheses; see the complete formal statement."
        ]
    if not rev["statement"] or generated_candidate:
        rev["statement"] = row["docstring"] or row.get("conclusion", row["formal_statement"])
    rev.setdefault(
        "readable_metadata",
        {
            "source": "automated",
            "method": "Compiled Lean binders/conclusion and existing mathematical docstrings",
            "limitations": (
                "Automatically assembled wording; the complete formal type and definition "
                "semantics are authoritative. No human interpretation review is implied."
            ),
        },
    )
    novelty = rev["novelty"]
    novelty.setdefault(
        "confidence",
        "not_claimed"
        if row["kind"] == "cite" and row.get("relation") != "generalizes"
        else "unassessed",
    )
    novelty.setdefault("assessment_method", "Automated provenance baseline (registry-baseline-v1)")
    novelty.setdefault(
        "potential_contribution",
        (
            "A reproducible machine-verified formalization and permanently identifiable "
            "mathematical statement. "
            + (
                "The source tag suggests a possible extension; "
                "its substance needs direct comparison."
                if row.get("relation") == "generalizes"
                else "Additional mathematical originality is not established by this baseline."
            )
        ),
    )
    if not novelty["assessment"]:
        novelty["assessment"] = (
            f"Automated repository inspection: compiled provenance is {row['kind']}"
            + (
                f", relating the declaration to {row['key']} "
                f"as {row.get('relation', 'unspecified')}"
                if row.get("key")
                else ""
            )
            + ". This records a research lead rather than a verified comparison with the full "
            "literature. An original tag is not evidence that the mathematics is new."
        )
        if row.get("key"):
            novelty["literature"] = [
                {
                    "key": row["key"],
                    "locator": row.get("locator")
                    or "Exact source locator not supplied in provenance",
                    "relationship": "related",
                    "comparison": (
                        "The compiled source annotation reports relation "
                        f"'{row.get('relation', 'unspecified')}'. "
                        "A direct comparison of hypotheses "
                        "and conclusions has not been performed by this automated baseline; "
                        "the full formal statement is available above."
                    ),
                }
            ]
        novelty["searches"] = [
            {
                "source": "Compiled provenance (automated; no external literature search)",
                "query": row["decl"] + "; source attribution and exact elaborated type",
                "date": dt.datetime.now(dt.UTC).date().isoformat(),
                "url": f"{repository}/blob/{rev['proof']['commit']}/"
                f"{rev['proof']['path']}#L{rev['proof']['line']}",
            }
        ]
        novelty["limitations"] = (
            "No external literature search or substantive novelty determination was performed "
            "by this baseline. Source annotations may be incomplete, and a generalization may "
            "be routine or already implicit in a known proof. Machine verification, citation "
            "eligibility and archival publication do not certify originality."
        )


def subject(record: Json, rev: Json) -> str:
    """Bind novelty and attribution reviews to exact identity, history and revision metadata."""
    if "metadata_origin" in rev:
        return str(rev["metadata_origin"]["subject_sha256"])
    return digest({"id": record["id"], "introduced": record["introduced"], "revision": rev})


def scholarly_revision(rev: Json) -> Json:
    """Canonical public projection of administrative prose; never alter mathematical content."""
    result = json.loads(json.dumps(rev))
    result.pop("metadata_origin", None)
    for author in result["authors"]:
        author["evidence"] = "Attribution recorded in the immutable scholarly metadata."
    if result.get("readable_metadata", {}).get("source") == "automated":
        result["readable_metadata"]["method"] = (
            "Rendering of the compiled theorem statement and hypotheses."
        )
        result["readable_metadata"]["limitations"] = (
            "The formal statement and pinned definition semantics are authoritative; "
            "review status is recorded separately."
        )
        if "assessment_method" in result["novelty"]:
            result["novelty"]["assessment_method"] = (
                "Automated literature comparison and machine-checked statement scope; "
                "review status is recorded separately."
            )
    return cast(Json, result)


def approval_marker(review: Json) -> str:
    """Return the exact structured consent marker required on the evidence service."""
    prefix = (
        "Publication-Approval"
        if review.get("authority") == "publication_approval" and review["decision"] == "approved"
        else "Attestation"
        if review["decision"] == "attested"
        else "Withdrawal"
    )
    return (
        f"Result-Registry-{prefix}: {review['scope']} {review['result_id']} "
        f"v{review['version']} sha256:{review['subject_sha256']}"
    )


def scholarly_review(review: Json) -> Json:
    """Keep structured consent evidence without administrative discussion."""
    result = dict(review)
    if result.get("authority") in {"publication_approval", "author_attestation"}:
        result["attestation"] = approval_marker(result)
    return result


def orcid_valid(value: str) -> bool:
    """Check the ISO 7064 MOD 11-2 ORCID checksum, including terminal X."""
    digits = value.rsplit("/", 1)[-1].replace("-", "")
    if not re.fullmatch(r"\d{15}[\dX]", digits):
        return False
    total = 0
    for digit in digits[:-1]:
        total = (total + int(digit)) * 2
    remainder = (12 - total % 11) % 11
    return digits[-1] == ("X" if remainder == 10 else str(remainder))


def readiness(rev: Json, bibliography: set[str]) -> list[str]:
    """Check citation metadata and machine evidence, independently of any novelty opinion."""
    missing = []
    for key in ("statement", "assumptions", "authors"):
        if not rev[key]:
            missing.append(key)
    if not rev.get("semantic_fingerprint"):
        missing.append("verified semantic dependencies")
    novelty = rev["novelty"]
    if any(entry["key"] not in bibliography for entry in novelty["literature"]):
        missing.append("valid bibliography keys")
    roles = {role for author in rev["authors"] for role in author["roles"]}
    if not roles:
        missing.append("authorship roles")
    return missing


def author_account(rev: Json, login: str) -> bool:
    """Check explicit theorem authorship metadata, never Git commit authorship."""
    return any(author.get("github") == login for author in rev["authors"])


def author_can_attest(rev: Json, scope: str, login: str) -> bool:
    """Require an explicit author account and the role appropriate to the claimed contribution."""
    roles = {
        role
        for author in rev["authors"]
        if author.get("github") == login
        for role in author["roles"]
    }
    if scope != "novelty":
        return bool(roles)
    if rev["classification"] == "unassessed":
        return bool(roles)  # An uncertainty opinion does not certify a new contribution.
    required = {
        "new_result": "mathematical-author",
        "novel_generalization": "mathematical-author",
        "original_proof": "proof-author",
        "literature_formalization": "formalizer",
    }
    return required.get(rev["classification"]) in roles


def assurance(record: Json, rev: Json, reviews: Json, policy: Json) -> str:
    """Disclose optional novelty review without gating verification, citation or publication."""
    matches = [
        r
        for r in reviews["reviews"]
        if r["result_id"] == record["id"]
        and r["version"] == rev["version"]
        and r["subject_sha256"] == subject(record, rev)
        and r["scope"] == "novelty"
    ]
    if any(r["decision"] in {"rejected", "withdrawn"} for r in matches):
        return "contested"
    independent, attested = set(), set()
    for review in matches:
        authority = review.get("authority", "independent_review")
        actor, scope = review["reviewer"], review["scope"]
        if (
            authority == "independent_review"
            and review["decision"] == "approved"
            and actor in policy["reviewers"][scope]
            and not author_account(rev, actor)
        ):
            independent.add(scope)
        elif (
            authority == "author_attestation"
            and review["decision"] == "attested"
            and author_can_attest(rev, scope, actor)
        ):
            attested.add(scope)
    if "novelty" in independent:
        return "independently_reviewed"
    if "novelty" in attested:
        return "author_attested"
    return "automated_assessment"


def has_human_novelty_review(record: Json, rev: Json, reviews: Json, policy: Json) -> bool:
    """Identify optional human novelty support; never use this as a publication/citation gate."""
    return assurance(record, rev, reviews, policy) in {"author_attested", "independently_reviewed"}


def load_intents(root: Path) -> Json:
    """Keep old registry snapshots readable before publication-intent support was introduced."""
    if not (root / "registry/publication-intents.json").exists():
        return {"schema_version": 1, "intents": []}
    return load(root, "publication-intents")


def publication_authorized(
    rev: Json, reviews: Json, policy: Json, result_id: str, intent_hash: str
) -> bool:
    """Require a separate, authenticated human approval of the concrete DOI and archive intent."""
    matches = [
        r
        for r in reviews["reviews"]
        if r["result_id"] == result_id
        and r["version"] == rev["version"]
        and r["scope"] == "doi_publication"
        and r["subject_sha256"] == intent_hash
    ]
    if any(r["decision"] in {"rejected", "withdrawn"} for r in matches):
        return False
    return any(
        (
            r.get("authority") == "publication_approval"
            and r["decision"] == "approved"
            and (
                r["reviewer"] in policy["reviewers"]["doi_publication"]
                or author_account(rev, r["reviewer"])
            )
        )
        or (
            r.get("authority", "independent_review") == "author_attestation"
            and r["decision"] == "attested"
            and author_can_attest(rev, "doi_publication", r["reviewer"])
        )
        or (
            r.get("authority", "independent_review") == "independent_review"
            and r["decision"] == "approved"
            and not author_account(rev, r["reviewer"])
            and r["reviewer"] in policy["reviewers"]["doi_publication"]
        )
        for r in matches
    )


def validate(
    root: Path,
    catalogue: Json,
    reviews: Json,
    policy: Json,
    publications: Json,
    *,
    evidence: Json | None = None,
) -> None:
    """Validate references, evidence, checksums and immutable provenance before rendering."""
    for name, value in (
        ("catalogue", catalogue),
        ("reviews", reviews),
        ("policy", policy),
        ("publications", publications),
    ):
        schema = json.loads(read_file(root, f"registry/schemas/{name}.schema.json"))
        schema_check(value, schema, name)
    bibliography = {entry.key for entry in parse(read_file(root, "docs/references.bib").decode())}
    indexed: dict[tuple[str, int], tuple[Json, Json]] = {}
    identities: set[str] = set()
    bindings: set[str] = set()
    identical_trees: dict[str, bool] = {}
    live = {row["decl"]: row for row in evidence["results"]} if evidence else None
    for record in catalogue["results"]:
        rid = record["id"]
        if rid in identities or not record["revisions"] or not record["bindings"]:
            raise ValueError(f"Duplicate identity or empty revision/binding history: {rid}")
        identities.add(rid)
        if record["current_declaration"] not in record["bindings"]:
            raise ValueError(f"{rid}: current declaration must be in binding history")
        if len(set(record["bindings"])) != len(record["bindings"]) or bindings.intersection(
            record["bindings"]
        ):
            raise ValueError(f"{rid}: a declaration belongs to multiple identities")
        bindings.update(record["bindings"])
        if record["lifecycle"] == "withdrawn" and not record["withdrawal_reason"].strip():
            raise ValueError(f"{rid}: withdrawal requires a reason; retain the identity")
        first = record["introduced"]
        if commit_date(root, first["commit"]) != first["date"]:
            raise ValueError(f"{rid}: introduction date differs from the public Git commit")
        intro_source = commit_file(root, first["commit"], first["path"]).decode()
        if not re.search(
            r"\b(?:theorem|lemma|instance)\s+"
            + re.escape(first["declaration_token"])
            + r"(?=[\s({:])",
            intro_source,
        ):
            raise ValueError(f"{rid}: introduction evidence lacks the declaration token")
        for number, rev in enumerate(record["revisions"], 1):
            if number != rev["version"]:
                raise ValueError(f"{rid}: revisions must be consecutively numbered from 1")
            if "metadata_origin" in rev:
                origin = rev["metadata_origin"]
                archived = git_show_catalogue(root, origin["commit"])
                if archived is None:
                    raise ValueError("Immutable metadata origin lacks catalogue")
                old_record = next(item for item in archived["results"] if item["id"] == rid)
                old_rev = old_record["revisions"][number - 1]
                if (
                    "metadata_origin" in old_rev
                    or old_record["introduced"] != record["introduced"]
                    or subject(old_record, old_rev) != origin["subject_sha256"]
                    or scholarly_revision(old_rev)
                    != {k: v for k, v in rev.items() if k != "metadata_origin"}
                ):
                    raise ValueError(
                        "Scholarly projection differs from its immutable metadata origin"
                    )
            indexed[rid, number] = (record, rev)
            proof = rev["proof"]
            source = commit_file(root, proof["commit"], proof["path"])
            if hashlib.sha256(source).hexdigest() != proof["source_sha256"]:
                raise ValueError(
                    f"{rid} v{number}: source hash differs from immutable proof commit"
                )
            if not 1 <= proof["line"] <= proof["end_line"] <= len(source.splitlines()):
                raise ValueError(f"{rid}: invalid proof range")
            if set(proof["axioms"]) - STANDARD_AXIOMS:
                raise ValueError(f"{rid}: forbidden axiom dependency")
            if rev.get("semantic_fingerprint"):
                semantic = {
                    "algorithm": rev["semantic_algorithm"],
                    "type": rev["statement_fingerprint"],
                    "definitions": rev["semantic_dependencies"],
                    "upstream_pins": rev["dependency_pins"],
                }
                if digest(semantic) != rev["semantic_fingerprint"]:
                    raise ValueError(f"{rid}: inconsistent semantic statement fingerprint")
            for author in rev["authors"]:
                if author["orcid"] and not orcid_valid(author["orcid"]):
                    raise ValueError(f"{rid}: invalid ORCID checksum")
                if not author["roles"] or len(set(author["roles"])) != len(author["roles"]):
                    raise ValueError(f"{rid}: missing or duplicate authorship roles")
            names = [(a["given_names"], a["family_names"]) for a in rev["authors"]]
            orcids = [a["orcid"] for a in rev["authors"] if a["orcid"]]
            if len(set(names)) != len(names) or len(set(orcids)) != len(orcids):
                raise ValueError(f"{rid}: duplicate author or ORCID")
            for entry in rev["novelty"]["literature"]:
                if entry["key"] not in bibliography:
                    raise ValueError(f"{rid}: unknown bibliography key {entry['key']}")
        if live is not None and record["lifecycle"] == "active":
            row = live.get(record["current_declaration"])
            if row is None:
                raise ValueError(
                    f"{rid}: declaration missing; bind its new name or withdraw the result"
                )
            if row["statement_fingerprint"] != record["revisions"][-1]["statement_fingerprint"]:
                raise ValueError(f"{rid}: statement drift; create and review a new revision")
            latest = record["revisions"][-1]
            if latest.get("semantic_fingerprint") != row.get("semantic_fingerprint"):
                raise ValueError(
                    f"{rid}: underlying definition semantics changed; review a new revision"
                )
            proof_commit = latest["proof"]["commit"]
            assert evidence is not None
            if proof_commit not in identical_trees:
                identical_trees[proof_commit] = not git(
                    root,
                    "diff",
                    proof_commit,
                    evidence["commit"],
                    "--",
                    "OptimizationDynamics",
                    "OptimizationDynamics.lean",
                    "lean-toolchain",
                    "lake-manifest.json",
                )
            if identical_trees[proof_commit] and (
                row["formal_statement"] != latest["formal_statement"]
                or row["axioms"] != latest["proof"]["axioms"]
            ):
                raise ValueError(f"{rid}: formal statement or axiom evidence differs from Lean")
    validate_source_evidence(root, catalogue, load_source_evidence(root))
    if live is not None and (unregistered := live.keys() - bindings):
        raise ValueError(f"New theorem candidates need registry sync: {sorted(unregistered)}")
    for record in catalogue["results"]:
        if record["replacement_id"] is not None and (
            record["replacement_id"] not in identities or record["replacement_id"] == record["id"]
        ):
            raise ValueError(f"{record['id']}: invalid replacement identity")
    review_keys: set[tuple[str, int, str, str, str, str]] = set()
    for review in reviews["reviews"]:
        key = review["result_id"], review["version"]
        review_key = (
            *key,
            review["scope"],
            review["subject_sha256"],
            review["reviewer"],
            review["evidence"],
        )
        if key not in indexed or review_key in review_keys:
            raise ValueError("Unknown result revision or duplicate/conflicting review")
        review_keys.add(review_key)
        _, reviewed_rev = indexed[key]
        authority = review.get("authority", "independent_review")
        if authority == "publication_approval":
            if (
                review["scope"] != "doi_publication"
                or review["decision"] not in {"approved", "rejected", "withdrawn"}
                or not review.get("attestation", "").strip()
                or not (
                    author_account(reviewed_rev, review["reviewer"])
                    or review["reviewer"] in policy["reviewers"]["doi_publication"]
                )
            ):
                raise ValueError(
                    "Publication approval must explicitly cover archival publication "
                    "and attribution"
                )
            evidence_pattern = r"/(?:issues|pull)/\d+#issuecomment-\d+"
        elif authority == "author_attestation":
            if (
                review["decision"] not in {"attested", "withdrawn"}
                or not author_can_attest(reviewed_rev, review["scope"], review["reviewer"])
                or not review.get("attestation", "").strip()
            ):
                raise ValueError(
                    "Author attestation requires the credited author's explicit scoped statement"
                )
            evidence_pattern = r"/(?:issues|pull)/\d+#issuecomment-\d+"
        else:
            if review["reviewer"] not in policy["reviewers"][review["scope"]] or review[
                "decision"
            ] not in {"approved", "rejected"}:
                raise ValueError("Review is not from a configured reviewer for this scope")
            if author_account(reviewed_rev, review["reviewer"]):
                raise ValueError(
                    "An author's own assessment must be disclosed as author attestation"
                )
            evidence_pattern = r"/pull/\d+#pullrequestreview-\d+"
        if not re.fullmatch(
            re.escape(catalogue["repository"]) + evidence_pattern, review["evidence"]
        ):
            raise ValueError("Evidence must identify the exact scoped review or author attestation")
    intents = load_intents(root)
    intent_map: dict[str, Json] = {}
    deposition_ids: set[int] = set()
    intent_versions: set[tuple[str, int]] = set()
    for intent in intents["intents"]:
        if ("publisher" in intent) != ("zenodo_owner_id" in intent):
            raise ValueError("Personal publication intents require both publisher and Zenodo owner")
        key = intent["result_id"], intent["version"]
        if (
            key not in indexed
            or intent["deposition_id"] in deposition_ids
            or key in intent_versions
        ):
            raise ValueError(
                "Publication intent has an unknown revision or reused deposit identity"
            )
        record, rev = indexed[key]
        if intent["metadata_sha256"] != subject(record, rev):
            raise ValueError("Publication intent does not match the exact theorem metadata")
        if intent["archive_filename"] != f"{intent['result_id']}-v{intent['version']}.zip":
            raise ValueError("Publication intent has an incorrect archive identity")
        deposition_ids.add(intent["deposition_id"])
        intent_versions.add(key)
        intent_map[digest(intent)] = intent
    seen_dois: set[str] = set()
    seen_versions: set[tuple[str, int]] = set()
    concept_owners: dict[str, str] = {}
    result_concepts: dict[tuple[str, int | None], str] = {}
    for publication in publications["publications"]:
        key = publication["result_id"], publication["version"]
        if key not in indexed or key in seen_versions or publication["doi"] in seen_dois:
            raise ValueError("Unknown or duplicate result DOI/version")
        seen_versions.add(key)
        seen_dois.add(publication["doi"])
        record, rev = indexed[key]
        if publication["metadata_sha256"] != subject(record, rev) or readiness(rev, bibliography):
            raise ValueError("DOI record must match verified, citation-ready theorem metadata")
        if publication["record_url"] not in {
            "https://zenodo.org/records/" + publication["doi"].split(".")[-1],
            "https://zenodo.org/record/" + publication["doi"].split(".")[-1],
        }:
            raise ValueError("DOI must match the published Zenodo record")
        if publication["concept_doi"] == publication["doi"]:
            raise ValueError("A version DOI and concept DOI must be distinct")
        if concept := publication["concept_doi"]:
            owner = concept_owners.setdefault(concept, publication["result_id"])
            archival_intent = intent_map.get(publication.get("intent_sha256", ""), {})
            context = (publication["result_id"], archival_intent.get("zenodo_owner_id"))
            previous_concept = result_concepts.setdefault(context, concept)
            if owner != publication["result_id"] or previous_concept != concept:
                raise ValueError(
                    "A concept DOI must identify one result and remain stable within its account"
                )
        if (
            publication.get("authorization_status") == "external_publication_observed"
            and "intent_sha256" not in publication
        ):
            raise ValueError("An externally observed publication requires a known archive intent")
        intent_hash = publication.get("intent_sha256", digest(publication))
        if "intent_sha256" in publication:
            intent = intent_map.get(intent_hash)
            if not intent or any(
                intent[field] != publication[field]
                for field in ("result_id", "version", "archive_sha256", "metadata_sha256")
            ):
                raise ValueError("Published DOI differs from its approved archive intent")
            if intent["reserved_doi"] != publication["doi"]:
                raise ValueError("Published DOI differs from the actually reserved DOI")
        if (
            not publication_authorized(rev, reviews, policy, key[0], intent_hash)
            and publication.get("authorization_status") != "external_publication_observed"
        ):
            raise ValueError(
                "DOI publication requires separate approval of the exact publication record"
            )
    if seen_dois.intersection(concept_owners):
        raise ValueError("A concept DOI cannot also be used as a version DOI")


def preserve_history(previous: Json, current: Json, previous_reviews: Json) -> None:
    """Protect identities, proof revisions, and approved research metadata from rewrites."""
    records = {record["id"]: record for record in current["results"]}
    for old in previous["results"]:
        if old["id"] not in records:
            raise ValueError(f"Permanent identity was deleted: {old['id']}")
        new = records[old["id"]]
        if new["introduced"] != old["introduced"] or not set(old["bindings"]) <= set(
            new["bindings"]
        ):
            raise ValueError(f"Introduction or binding history was rewritten: {old['id']}")
        if len(new["revisions"]) < len(old["revisions"]):
            raise ValueError("An immutable result revision was removed")
        for before, after in zip(old["revisions"], new["revisions"], strict=False):
            for key in (
                "version",
                "formal_statement",
                "statement_fingerprint",
                "fingerprint_algorithm",
                "proof",
                "provenance",
            ):
                if before[key] != after[key]:
                    raise ValueError(f"Immutable {key} changed for {old['id']}; append a revision")
            for key in (
                "semantic_algorithm",
                "semantic_fingerprint",
                "semantic_dependencies",
                "dependency_pins",
            ):
                if key in before and before[key] != after.get(key):
                    raise ValueError("Immutable semantic context changed; append a revision")
            was_citable = not readiness(
                before, {item["key"] for item in before["novelty"]["literature"]}
            )
            was_reviewed = any(
                r["result_id"] == old["id"]
                and r["version"] == before["version"]
                and r["subject_sha256"] == subject(old, before)
                for r in previous_reviews["reviews"]
            )
            projection = (
                "metadata_origin" in after
                and scholarly_revision(before) == scholarly_revision(after)
                and subject(old, before) == subject(new, after)
            )
            if before != after and not projection and (was_citable or was_reviewed):
                raise ValueError(
                    "Approved revision or citation-ready metadata changed; append a new revision"
                )


T = TypeVar("T")
# Seconds to wait for a single response. Zenodo's public API regularly takes 20-30 s to answer.
TIMEOUT = 60


def retry(operation: Callable[[], T], attempts: int = 3) -> T:
    """Retry bounded transient failures; mutations must reconcile remote state before retrying."""
    for attempt in range(attempts):
        try:
            return operation()
        except (OSError, ValueError) as error:
            transient = (
                isinstance(error, OSError)
                and (
                    not isinstance(error, urllib.error.HTTPError)
                    or error.code in {429, 500, 502, 503, 504}
                )
            ) or bool(re.search(r"HTTP (429|500|502|503|504)\b", str(error)))
            if not transient or attempt + 1 == attempts:
                raise
            time.sleep(2**attempt)
    raise AssertionError("Unreachable retry state")


def remote_json(url: str) -> Json:
    """Read public review/DOI evidence with a bounded timeout and no write operations."""
    headers = {"Accept": "application/json", "User-Agent": "OptimizationDynamics-result-registry"}
    if url.startswith("https://api.github.com/") and (token := os.environ.get("GITHUB_TOKEN")):
        headers["Authorization"] = f"Bearer {token}"
    request = urllib.request.Request(url, headers=headers)

    def read() -> Json:
        with urllib.request.urlopen(request, timeout=TIMEOUT) as response:
            return cast(Json, json.load(response))

    return retry(read)


def archive_sha256(url: str, expected_size: int) -> str:
    """Independently hash deposited bytes, checking HTTPS origin and bounded download size."""
    limit = 2 * 1024**3
    target = urlsplit(url)
    if (
        target.scheme != "https"
        or target.hostname != "zenodo.org"
        or target.username
        or target.port not in {None, 443}
    ):
        raise ValueError("A deposited archive must be served from HTTPS Zenodo")
    if type(expected_size) is not int or not 0 < expected_size <= limit:
        raise ValueError("Invalid or oversized deposited archive")
    request = urllib.request.Request(
        url, headers={"User-Agent": "OptimizationDynamics-result-registry"}
    )

    def download() -> str:
        checksum, received = hashlib.sha256(), 0
        with urllib.request.urlopen(request, timeout=TIMEOUT) as response:
            final = urlsplit(response.geturl())
            if (
                final.scheme != "https"
                or final.hostname != "zenodo.org"
                or final.port not in {None, 443}
                or final.username
            ):
                raise ValueError("Zenodo archive redirected outside its verified origin")
            while chunk := response.read(256 * 1024):
                received += len(chunk)
                if received > expected_size or received > limit:
                    raise ValueError("Deposited archive is larger than its recorded size")
                checksum.update(chunk)
        if received != expected_size:
            raise ValueError("Deposited archive was truncated or differs from its recorded size")
        return checksum.hexdigest()

    return retry(download)


def resolve_public_doi(doi: str, record_url: str) -> str:
    """Verify the selected public DOI resolver reaches the exact archival version."""
    if not re.fullmatch(r"10\.5281/zenodo\.[0-9]+", doi):
        raise ValueError("Unsupported archival DOI authority")
    resolver = os.environ.get("RESULT_REGISTRY_DOI_RESOLVER", "provider")
    if resolver not in {"provider", "global"}:
        raise ValueError("DOI resolver must be provider or global")
    url = f"https://doi.org/{doi}" if resolver == "global" else f"https://zenodo.org/doi/{doi}"
    request = urllib.request.Request(url, headers={"User-Agent": "scholarly-result-registry/1.0"})

    def resolve() -> str:
        with urllib.request.urlopen(request, timeout=TIMEOUT) as response:
            return f"{response.status} {response.geturl().rstrip('/')}"

    if retry(resolve) != f"200 {record_url.rstrip('/')}":
        raise ValueError("Public DOI resolver does not reach the recorded archival version")
    return url


def verify_remote_reviews(
    root: Path, catalogue: Json, reviews: Json, publications: Json
) -> list[Json]:
    """Authenticate recorded approvals against GitHub and published DOI metadata against Zenodo."""
    policy = load(root, "policy")
    for review in reviews["reviews"]:
        evidence_id = review["evidence"].rsplit("-", 1)[1]
        repo = catalogue["repository"].removeprefix("https://github.com/")
        authority = review.get("authority", "independent_review")
        if authority in {"author_attestation", "publication_approval"}:
            actual = remote_json(
                f"https://api.github.com/repos/{repo}/issues/comments/{evidence_id}"
            )
            if (
                actual["user"]["login"] != review["reviewer"]
                or actual.get("html_url") != review["evidence"]
            ):
                raise ValueError("Approval or attestation is not from its recorded human account")
            if review["attestation"] not in actual.get("body", ""):
                raise ValueError(
                    "GitHub comment does not contain the exact approval or attestation"
                )
            prefix = (
                "Publication-Approval"
                if authority == "publication_approval" and review["decision"] == "approved"
                else "Attestation"
                if review["decision"] == "attested"
                else "Withdrawal"
            )
            submitted_at = actual["created_at"]
        else:
            pr = review["evidence"].split("/pull/", 1)[1].split("#", 1)[0]
            actual = remote_json(
                f"https://api.github.com/repos/{repo}/pulls/{pr}/reviews/{evidence_id}"
            )
            expected = "APPROVED" if review["decision"] == "approved" else "CHANGES_REQUESTED"
            current = next(r for r in catalogue["results"] if r["id"] == review["result_id"])
            current_rev = current["revisions"][review["version"] - 1]
            effective = (
                publication_authorized(
                    current_rev, reviews, policy, current["id"], review["subject_sha256"]
                )
                if review["scope"] == "doi_publication"
                else review["subject_sha256"] == subject(current, current_rev)
                and has_human_novelty_review(current, current_rev, reviews, policy)
                and current["lifecycle"] == "active"
            )
            dismissed_history = actual["state"] == "DISMISSED" and not effective
            if (
                actual["user"]["login"] != review["reviewer"]
                or (actual["state"] != expected and not dismissed_history)
                or actual["commit_id"] != review["reviewed_commit"]
            ):
                raise ValueError("Recorded approval differs from the actual GitHub review")
            prefix, submitted_at = "Review", actual["submitted_at"]
        marker = (
            f"Result-Registry-{prefix}: {review['scope']} {review['result_id']} "
            f"v{review['version']} sha256:{review['subject_sha256']}"
        )
        if marker not in [line.strip() for line in actual.get("body", "").splitlines()]:
            raise ValueError(
                "GitHub evidence does not explicitly approve the recorded scope and hash"
            )
        submitted = dt.datetime.fromisoformat(submitted_at.replace("Z", "+00:00"))
        if submitted.astimezone(dt.UTC).date().isoformat() != review["date"]:
            raise ValueError("Review date differs from the authenticated GitHub submission")
        snapshot = git_show_catalogue(root, review["reviewed_commit"])
        if snapshot is None:
            raise ValueError("Reviewed commit lacks catalogue")
        match = next(r for r in snapshot["results"] if r["id"] == review["result_id"])
        if review["scope"] == "doi_publication":
            intents = load_intents(root)
            intent = next(
                (item for item in intents["intents"] if digest(item) == review["subject_sha256"]),
                None,
            )
            if intent:
                snapshot_intents = json.loads(
                    git(
                        root,
                        "show",
                        f"{review['reviewed_commit']}:registry/publication-intents.json",
                    )
                )
                if intent not in snapshot_intents["intents"]:
                    raise ValueError(
                        "Publication authorization did not cover this exact archive intent"
                    )
                expected_hash = digest(intent)
            else:
                ledger = json.loads(
                    git(root, "show", f"{review['reviewed_commit']}:registry/publications.json")
                )
                publication = next(
                    p
                    for p in ledger["publications"]
                    if (p["result_id"], p["version"]) == (review["result_id"], review["version"])
                )
                expected_hash = digest(publication)
        else:
            expected_hash = subject(match, match["revisions"][review["version"] - 1])
        if expected_hash != review["subject_sha256"]:
            raise ValueError("GitHub review did not cover this exact metadata subject")
    verification = []
    for publication in publications["publications"]:
        record_id = publication["record_url"].rsplit("/", 1)[1]
        actual = remote_json(f"https://zenodo.org/api/records/{record_id}")
        if actual.get("doi") != publication["doi"] or actual.get("submitted") is False:
            raise ValueError("DOI has not been confirmed by the public Zenodo record")
        bound_intent = next(
            (
                item
                for item in load_intents(root)["intents"]
                if digest(item) == publication.get("intent_sha256")
            ),
            None,
        )
        if bound_intent and "zenodo_owner_id" in bound_intent:
            owners = {str(owner["id"]) for owner in actual.get("owners", [])}
            if str(bound_intent["zenodo_owner_id"]) not in owners:
                raise ValueError("Published record belongs to a different personal Zenodo account")
        registered = next(r for r in catalogue["results"] if r["id"] == publication["result_id"])
        rev = registered["revisions"][publication["version"] - 1]
        metadata = actual["metadata"]
        if (
            registered["id"] not in metadata.get("keywords", [])
            or metadata.get("version") != str(publication["version"])
            or metadata.get("title") != rev["title"]
            or subject(registered, rev) not in metadata.get("description", "")
        ):
            raise ValueError("Zenodo DOI belongs to different theorem metadata")
        expected_creators = [
            (a["family_names"] + ", " + a["given_names"], (a["orcid"] or "").rsplit("/", 1)[-1])
            for a in rev["authors"]
        ]
        actual_creators = [
            (a.get("name", ""), (a.get("orcid") or "").rsplit("/", 1)[-1])
            for a in metadata.get("creators", [])
        ]
        if actual_creators != expected_creators:
            raise ValueError("Published Zenodo attribution differs from the approved archive")
        if metadata.get("publication_date") != publication["published_date"] or (
            publication["concept_doi"] is not None
            and actual.get("conceptdoi") != publication["concept_doi"]
        ):
            raise ValueError("Publication date or concept DOI differs from the public record")
        filename = f"{publication['result_id']}-v{publication['version']}.zip"
        files = [file for file in actual.get("files", []) if file.get("key") == filename]
        if len(files) != 1:
            raise ValueError("Zenodo record lacks the uniquely identified theorem archive")
        deposited = files[0]
        download = deposited["links"].get("content", deposited["links"].get("self"))
        actual_hash = archive_sha256(download, deposited["size"])
        if actual_hash != publication["archive_sha256"]:
            raise ValueError("Deposited Zenodo archive bytes differ from the approved SHA-256")
        resolver = resolve_public_doi(publication["doi"], publication["record_url"])
        verification.append(
            {
                "result_id": publication["result_id"],
                "version": publication["version"],
                "doi": publication["doi"],
                "doi_resolver": resolver,
                "archive_sha256": actual_hash,
                "metadata_sha256": publication["metadata_sha256"],
                "checked_at": dt.datetime.now(dt.UTC).isoformat(),
                "status": "published-archive-verified",
            }
        )
    return verification


def main(argv: list[str] | None = None) -> int:
    """Extract, validate, bind, render, or prepare reviewed research result releases."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "command",
        choices=(
            "sync",
            "validate",
            "build",
            "bind",
            "revise",
            "review-digest",
            "prepare-release",
            "audit-source",
        ),
    )
    parser.add_argument(
        "--revise",
        action="store_true",
        help="append changed statement revisions; previous revisions stay immutable",
    )
    parser.add_argument(
        "--verify", action="store_true", help="rebuild Lean and compare fresh verification evidence"
    )
    parser.add_argument("--check-remote-reviews", action="store_true")
    parser.add_argument(
        "--base", help="Git ref used to protect previously assigned identities and revisions"
    )
    parser.add_argument("--id", help="permanent result ID (bind / review-digest / audit-source)")
    parser.add_argument("--declaration", help="new fully qualified Lean name (bind)")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--release-version")
    parser.add_argument("--release-date")
    parser.add_argument("--ids", help="comma-separated result IDs (prepare-release / audit-source)")
    args = parser.parse_args(argv)
    try:
        catalogue, reviews, policy, publications = (
            load(ROOT, name) for name in ("catalogue", "reviews", "policy", "publications")
        )
        evidence = (
            extract(ROOT)
            if args.verify or args.command in {"sync", "bind", "revise", "prepare-release"}
            else None
        )
        if args.command == "sync":
            assert evidence is not None
            added = sync(ROOT, catalogue, evidence, revisions=args.revise)
            validate(ROOT, catalogue, reviews, policy, publications, evidence=evidence)
            write_catalogue(ROOT, catalogue)
            print(f"Registry: allocated {added} IDs; {len(catalogue['results'])} results.")
        elif args.command in {"bind", "revise"}:
            if not args.id or evidence is None:
                raise ValueError("bind/revise requires --id")
            record = next(r for r in catalogue["results"] if r["id"] == args.id)
            declaration = args.declaration or record["current_declaration"]
            if args.command == "bind" and not args.declaration:
                raise ValueError("bind requires --declaration")
            row = next(r for r in evidence["results"] if r["decl"] == declaration)
            if (
                row["statement_fingerprint"] != record["revisions"][-1]["statement_fingerprint"]
                and not args.revise
                and args.command != "revise"
            ):
                raise ValueError(
                    "Binding has a different statement; review it and use bind --revise"
                )
            if args.command == "revise" or args.revise:
                previous = record["revisions"][-1]
                record["revisions"].append(
                    revision(row, evidence, previous["version"] + 1, previous)
                )
            record["current_declaration"] = declaration
            if declaration not in record["bindings"]:
                record["bindings"].append(declaration)
            validate(ROOT, catalogue, reviews, policy, publications, evidence=evidence)
            write_catalogue(ROOT, catalogue)
        else:
            validate(ROOT, catalogue, reviews, policy, publications, evidence=evidence)
        if args.base:
            for name in (
                "catalogue",
                "reviews",
                "publications",
                "publication-intents",
                "source-evidence",
            ):
                if name == "catalogue":
                    old_catalogue = git_show_catalogue(ROOT, args.base)
                    if old_catalogue is None:
                        break  # First introduction of this infrastructure.
                    previous = old_catalogue
                    continue
                exists = subprocess.run(
                    ["git", "cat-file", "-e", f"{args.base}:registry/{name}.json"],
                    cwd=ROOT,
                    capture_output=True,
                    check=False,
                )
                if exists.returncode and name in {"publication-intents", "source-evidence"}:
                    continue  # Additive upgrade from the original registry format.
                if exists.returncode:
                    raise ValueError(f"Base history lacks {name}")
                old = json.loads(git(ROOT, "show", f"{args.base}:registry/{name}.json"))
                if name == "reviews":
                    preserve_history(previous, catalogue, old)
                    if any(
                        scholarly_review(item)
                        not in [scholarly_review(r) for r in reviews["reviews"]]
                        for item in old["reviews"]
                    ):
                        raise ValueError("Review audit history was removed or rewritten")
                elif name == "publications" and any(
                    item not in publications["publications"] for item in old["publications"]
                ):
                    raise ValueError("Published DOI history was removed or rewritten")
                elif name == "publication-intents" and any(
                    item not in load_intents(ROOT)["intents"] for item in old["intents"]
                ):
                    raise ValueError("Publication-intent history was removed or rewritten")
                elif name == "source-evidence":
                    preserve_source_evidence(old, load_source_evidence(ROOT))
        verification = []
        if args.check_remote_reviews or args.command == "prepare-release":
            verification = verify_remote_reviews(ROOT, catalogue, reviews, publications)
        if args.command == "audit-source":
            selected = {
                value.strip() for value in (args.ids or args.id or "").split(",") if value.strip()
            }
            if not selected:
                raise ValueError("audit-source requires --id or --ids")
            if args.id and args.ids:
                raise ValueError("Choose --id or --ids for audit-source, not both")
            if unknown := selected - {record["id"] for record in catalogue["results"]}:
                raise ValueError(f"Unknown source-audit result IDs: {sorted(unknown)}")
            before = load_source_evidence(ROOT)
            ledger = copy.deepcopy(before)
            existing = {entry["result_id"] for entry in ledger["addenda"]}
            for record in catalogue["results"]:
                if record["id"] in selected - existing:
                    ledger["addenda"].append(source_evidence_addendum(ROOT, record))
            validate_source_evidence(ROOT, catalogue, ledger)
            preserve_source_evidence(before, ledger)
            added = len(ledger["addenda"]) - len(before["addenda"])
            if added:
                write_json(ROOT / "registry/source-evidence.json", ledger)
            print(f"Source audit: appended {added} addenda; original records retained.")
        elif args.command == "review-digest":
            record = next(r for r in catalogue["results"] if r["id"] == args.id)
            print(subject(record, record["revisions"][-1]))
        elif args.command in {"build", "prepare-release"}:
            if args.output is None:
                raise ValueError("Choose a fresh --output directory")
            from result_publication import build_catalogue, prepare_release  # noqa: PLC0415

            if args.command == "build":
                build_catalogue(
                    ROOT,
                    args.output,
                    catalogue,
                    reviews,
                    policy,
                    publications=publications,
                    verification=verification,
                )
            else:
                if not args.release_version or not args.release_date:
                    raise ValueError("Supply an actual --release-version and --release-date")
                prepare_release(
                    ROOT,
                    args.output,
                    catalogue,
                    reviews,
                    policy,
                    publications=publications,
                    version=args.release_version,
                    date=args.release_date,
                    ids=set(args.ids.split(",")) if args.ids else None,
                )
        print("Registry validation passed.")
    except (
        OSError,
        ValueError,
        TypeError,
        KeyError,
        StopIteration,
        subprocess.CalledProcessError,
    ) as error:
        print(f"Result registry: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
