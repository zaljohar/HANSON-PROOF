#!/usr/bin/env bash
# Run from the repository root after the pinned Lean 4.19 build.
# Build a separate full-export executable, leaving the endpoint exporter intact.
set -euo pipefail
mkdir -p "${1:?usage: bash tools/proofgraph/export.sh WORK_DIRECTORY}"
work=$(cd "$1" && pwd)
dir=$(mktemp -d "$work/exporter.XXXXXXXX")
cp verification/current/independent/exporter/{Export419.lean,lakefile.toml,lean-toolchain} "$dir/"
cp "$(dirname "$0")/ExportAll.lean" "$dir/Main.lean"
(cd "$dir" && lake build)
lake --packages=local.json env "$dir/.lake/build/bin/leanexport419" > "$dir/safe.ndjson"
test -s "$dir/safe.ndjson"
mv "$dir/safe.ndjson" "$work/safe.ndjson"
