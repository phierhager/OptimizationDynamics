"""Synchronize verified data without force pushes or bypassing repository protections."""

from __future__ import annotations

import argparse
import json
import os
import subprocess
from pathlib import Path
from typing import Any

from result_registry import ROOT, Json, load, validate, write_json

LEDGERS = {"reviews": "reviews", "publications": "publications", "publication-intents": "intents"}
ALLOWED = {f"registry/{name}.json" for name in LEDGERS}
BRANCH = "automation/registry-ledgers"


def command(root: Path, *args: str, check: bool = True) -> subprocess.CompletedProcess[str]:
    """Keep remote names, paths and scholarly content out of shell interpolation."""
    return subprocess.run(args, cwd=root, text=True, capture_output=True, check=check)


def queued_pr(root: Path) -> Json | None:
    """Find the single resumable scholarly data queue."""
    rows = json.loads(
        command(
            root,
            "gh",
            "pr",
            "list",
            "--head",
            BRANCH,
            "--state",
            "open",
            "--json",
            "number,url,isCrossRepository,headRefOid",
        ).stdout
    )
    same = [row for row in rows if not row["isCrossRepository"]]
    if len(same) > 1:
        raise ValueError("The scholarly synchronization queue is ambiguous")
    return same[0] if same else None


def resume(root: Path) -> bool:
    """Queue a data-only PR for policy-controlled merging; never approve reviews or force it."""
    pr = queued_pr(root)
    if not pr:
        return False
    files = json.loads(
        command(root, "gh", "pr", "view", str(pr["number"]), "--json", "files").stdout
    )
    if any(row["path"] not in ALLOWED for row in files["files"]):
        raise ValueError("The scholarly synchronization PR contains non-ledger changes")
    configured = os.environ.get("RESULT_REGISTRY_REQUIRED_CHECKS_JSON") or json.dumps(
        [
            "Python tooling (ruff, mypy --strict, pytest)",
            "Lean (build, lint, test, audit, imports, citations)",
            "registry",
        ]
    )
    required = set(json.loads(configured))
    if not required or not all(isinstance(name, str) and name for name in required):
        raise ValueError("Configure a nonempty set of required scholarly CI checks")
    repository = load(root, "catalogue")["repository"].removeprefix("https://github.com/")
    checks: dict[str, Json] = {}
    for page in range(1, 11):
        response = json.loads(
            command(
                root,
                "gh",
                "api",
                f"repos/{repository}/commits/{pr['headRefOid']}/check-runs?per_page=100&page={page}&filter=latest",
            ).stdout
        )
        for row in response["check_runs"]:
            if row.get("app", {}).get("slug") == "github-actions":
                checks[row["name"]] = row
        if len(response["check_runs"]) < 100:
            break
    if any(
        name not in checks
        or checks[name].get("status") != "completed"
        or checks[name].get("conclusion") != "success"
        for name in required
    ):
        print("Ledger PR is awaiting successful required CI: " + pr["url"])
        return True
    result = command(
        root,
        "gh",
        "api",
        "--method",
        "PUT",
        f"repos/{repository}/pulls/{pr['number']}/merge",
        "-f",
        "merge_method=merge",
        "-f",
        f"sha={pr['headRefOid']}",
        check=False,
    )
    if result.returncode:
        print("Ledger PR remains subject to repository policy: " + pr["url"])
    return queued_pr(root) is not None


def merge_rows(name: str, remote: Json, local: Json) -> Json:
    """Union immutable observations and reject conflicting archives or attribution evidence."""
    field = LEDGERS[name]
    rows: dict[tuple[Any, ...], Json] = {}
    for row in [*remote[field], *local[field]]:
        key: tuple[Any, ...] = (row["result_id"], row["version"])
        if name == "reviews":
            key += (row["scope"], row["subject_sha256"], row["reviewer"], row["evidence"])
        previous = rows.get(key)
        if previous is not None:
            # Equivalent observations can be recorded from different reachable intent commits.
            ignored = {"reviewed_commit"} if name == "reviews" else {"authorization_status"}
            if {k: v for k, v in previous.items() if k not in ignored} != {
                k: v for k, v in row.items() if k not in ignored
            }:
                raise ValueError(f"Conflicting immutable {name} observation for {key}")
        else:
            rows[key] = row
    return {"schema_version": 1, field: list(rows.values())}


def sync(root: Path, default_branch: str) -> str:
    """Commit data, push if permitted, otherwise use a checked automatically merged data PR."""
    if os.environ.get("GITHUB_ACTIONS") != "true":
        raise ValueError("Ledger synchronization runs only in an explicitly selected CI checkout")
    changed = command(root, "git", "diff", "HEAD", "--name-only").stdout.splitlines()
    if set(changed) - ALLOWED:
        raise ValueError("Refusing to synchronize changes outside the scholarly data allowlist")
    if not changed:
        return "unchanged"
    command(root, "git", "config", "user.name", "github-actions[bot]")
    command(
        root, "git", "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com"
    )
    local = {name: load(root, name) for name in LEDGERS}
    command(root, "git", "fetch", "origin", default_branch)
    target = f"origin/{default_branch}"
    for name in LEDGERS:
        remote = json.loads(command(root, "git", "show", f"{target}:registry/{name}.json").stdout)
        local[name] = merge_rows(name, remote, local[name])
    if pr := queued_pr(root):
        command(root, "git", "fetch", "origin", BRANCH)
        for name in LEDGERS:
            queued = json.loads(
                command(root, "git", "show", f"origin/{BRANCH}:registry/{name}.json").stdout
            )
            local[name] = merge_rows(name, queued, local[name])
        queued_same = all(
            local[name]
            == json.loads(
                command(root, "git", "show", f"origin/{BRANCH}:registry/{name}.json").stdout
            )
            for name in LEDGERS
        )
        changed_sources = (
            set(
                command(
                    root, "git", "diff", "--name-only", target, f"origin/{BRANCH}"
                ).stdout.splitlines()
            )
            - ALLOWED
        )
        if queued_same and not changed_sources:
            return "queued_for_protected_merge"
    # The allowlist above and saved JSON observations make this safe in the ephemeral CI checkout.
    command(root, "git", "reset", "--hard", target)
    for name, value in local.items():
        write_json(root / f"registry/{name}.json", value)
    validate(
        root, load(root, "catalogue"), local["reviews"], load(root, "policy"), local["publications"]
    )
    command(root, "git", "add", "--", *sorted(ALLOWED))
    if command(root, "git", "diff", "--cached", "--quiet", check=False).returncode == 0:
        return "unchanged"
    command(
        root,
        "git",
        "-c",
        "user.name=github-actions[bot]",
        "-c",
        "user.email=41898282+github-actions[bot]@users.noreply.github.com",
        "commit",
        "-m",
        "Synchronize verified scholarly records",
    )
    pushed = command(root, "git", "push", "origin", f"HEAD:{default_branch}", check=False)
    if pushed.returncode == 0:
        return "synchronized"
    # Preserve the existing queue as an ancestor. There is no force-push, including on retries.
    if pr:
        command(root, "git", "merge", "-s", "ours", "--no-edit", f"origin/{BRANCH}")
    command(root, "git", "push", "origin", f"HEAD:{BRANCH}")
    if not pr:
        body = root / ".lake/build/ledger-pr-body.md"
        body.parent.mkdir(parents=True, exist_ok=True)
        body.write_text(
            "Synchronize checksum-bound archival intents, authenticated approval evidence "
            "and verified public publication records. Only scholarly ledger files change.\n"
        )
        command(
            root,
            "gh",
            "pr",
            "create",
            "--base",
            default_branch,
            "--head",
            BRANCH,
            "--title",
            "Synchronize verified scholarly records",
            "--body-file",
            str(body),
        )
    # workflow_dispatch is supported even when the data PR was created using GITHUB_TOKEN.
    for workflow in ("ci.yml", "result-registry.yml"):
        command(root, "gh", "workflow", "run", workflow, "--ref", BRANCH)
    resume(root)
    return "queued_for_protected_merge"


def main() -> None:
    """Operate the dedicated ledger queue with the configured repository automation identity."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--default-branch", default=os.environ.get("DEFAULT_BRANCH", "main"))
    parser.add_argument("--resume", action="store_true")
    args = parser.parse_args()
    if args.resume:
        pending = resume(ROOT)
        if path := os.environ.get("GITHUB_ENV"):
            with Path(path).open("a") as output:
                output.write(f"RESULT_REGISTRY_LEDGER_PENDING={str(pending).lower()}\n")
        if not pending and os.environ.get("GITHUB_ACTIONS") == "true":
            if command(ROOT, "git", "status", "--porcelain").stdout:
                raise ValueError("Refresh the data queue only from a clean CI checkout")
            command(ROOT, "git", "fetch", "origin", args.default_branch)
            command(ROOT, "git", "reset", "--hard", f"origin/{args.default_branch}")
        print("Ledger queue pending: " + str(pending).lower())
    else:
        print(sync(ROOT, args.default_branch))


if __name__ == "__main__":
    main()
