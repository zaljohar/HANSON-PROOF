#!/usr/bin/env bash
# Additional coverage beyond the named endpoints. Run after native verification.
set -euo pipefail
whole=$(cd "$(dirname "$0")" && pwd)
cd "$whole/../../../.."
temp=$(mktemp -d)
printf 'Full proof export stored at %s/safe.ndjson\n' "$temp"
lake --packages=local.json env lean --trust=0 --run "$whole/AllSafe.lean" \
  > "$temp/safe.ndjson" 2> "$whole/export.log"
(cd "$temp" && sha256sum safe.ndjson) > "$whole/safe.sha256"
python3 "$whole/coverage.py" "$temp/safe.ndjson" verification/current/checks.json | tee "$whole/coverage.log"
status=0
lake check --paranoid --from-export="$temp/safe.ndjson" > "$whole/full.log" 2>&1 || status=$?
printf '%s\n' "$status" > "$whole/full.exit"
cat "$whole/full.log"
exit "$status"
