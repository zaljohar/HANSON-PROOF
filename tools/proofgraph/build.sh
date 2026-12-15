#!/usr/bin/env bash
# Run after scripts/verify.py in a checkout of main with Lean 4.19 on PATH.
set -euo pipefail
work=${1:?expected work directory}
repo=${2:-zaljohar/HANSON-PROOF}
sha=${3:-$(git rev-parse HEAD)}
mkdir -p "$work"
work=$(cd "$work" && pwd)
tools=tools/proofgraph
npm ci --prefix "$tools" --ignore-scripts --no-audit --no-fund
python3 -m unittest discover -s "$tools"
node --check "$tools/web/explorer.js"
bash "$tools/export.sh" "$work"
lake --packages=local.json env lean --trust=0 "$tools/Extract.lean" > "$work/rows.ndjson"
python3 "$tools/generate.py" --project . --rows "$work/rows.ndjson" \
  --export "$work/safe.ndjson" --out "$work/site" --repo "$repo" --sha "$sha"
