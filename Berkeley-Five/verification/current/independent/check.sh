#!/usr/bin/env bash
# Run from the built project with Lean 4.36.0 on PATH, or pass --replay
# to check the separate download. All five external checkers are required.
set -euo pipefail
v=$(cd "$(dirname "$0")" && pwd)
cd "$v/../../.."
bin="$(lean --print-prefix)/bin"
"$bin/lean" --version | grep -F 'version 4.36.0,'
tools=(lake lean leanexport leanchecker leanchecker-paranoid lean4lean nanoda_bin con-leche con-ron)
case "${1:-}" in
  "")
    mapfile -t items < "$v/endpoints.txt"
    lake --packages=local.json env "$bin/leanexport" Boffa -- "${items[@]}" > "$v/endpoints.ndjson"
    cd "$v"
    (cd "$bin" && sha256sum "${tools[@]}") > checker-binaries.sha256
    sha256sum endpoints.ndjson > endpoint-export.sha256
    zstd -q -f -9 endpoints.ndjson
    sha256sum endpoints.ndjson.zst > compressed.sha256
    ;;
  --replay)
    cd "$v"
    sha256sum -c compressed.sha256
    zstd -q -d -f endpoints.ndjson.zst
    ;;
  *) echo "Usage: bash $0 [--replay]" >&2; exit 2 ;;
esac
sha256sum -c endpoint-export.sha256
python3 inventory.py > inventory.log
tail -1 inventory.log
# An extra direct run enforces NanoDa's hard-error setting as well.
record() {
  local label=$1 status=0
  shift
  printf '%q ' "$@" > "$label.command"
  printf '\n' >> "$label.command"
  "$@" > "$label.log" 2>&1 || status=$?
  printf '%s\n' "$status" > "$label.exit"
  cat "$label.log"
  return "$status"
}
record nanoda-strict "$bin/nanoda_bin" nanoda-config.json
record paranoid "$bin/lake" check --paranoid --from-export="$v/endpoints.ndjson"
for checker in 'Lean paranoid' lean4lean nanoda con-leche con-ron 'Lean default'; do
  grep -Fxq "$checker kernel accepts the solution" paranoid.log
done
for checker in con-leche con-ron; do
  grep -Eq "^$checker: accepted [1-9][0-9]* declarations \\(--verified\\)" paranoid.log
done
sha256sum -c endpoint-export.sha256
echo 'FIVE_CHECKERS_PASS'
