#!/usr/bin/env bash
# Replay the compiled library and independently check the full export.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1

lake env leanchecker OptimizationDynamics

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT

fetch_checker() {
  local url=$1 revision=$2 directory=$3
  git init -q "$directory"
  git -C "$directory" fetch --quiet --depth=1 "$url" "$revision"
  git -C "$directory" checkout --quiet --detach FETCH_HEAD
}

# lean4export v4.34.0 and the nanoda debug revision with support for current Lean primitives.
fetch_checker https://github.com/leanprover/lean4export.git \
  076e8e57707e813375e8f9da8bf989799ace9680 "$scratch/lean4export"
fetch_checker https://github.com/ammkrn/nanoda_lib.git \
  e5438ac0a85a036b6dfe093aa457bc3448498014 "$scratch/nanoda"
cp lean-toolchain "$scratch/lean4export/lean-toolchain"
(cd "$scratch/lean4export" && lake build)
cargo build --locked --release --manifest-path "$scratch/nanoda/Cargo.toml" \
  --target-dir "$scratch/nanoda/target"

lake env "$scratch/lean4export/.lake/build/bin/lean4export" OptimizationDynamics.All > "$scratch/export"
test -s "$scratch/export"
cat > "$scratch/check.json" <<EOF
{
  "export_file_path": "$scratch/export",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound", "Lean.trustCompiler"],
  "unpermitted_axiom_hard_error": false,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
EOF
"$scratch/nanoda/target/release/nanoda_bin" "$scratch/check.json"
