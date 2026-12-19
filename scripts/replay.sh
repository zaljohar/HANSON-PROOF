#!/usr/bin/env bash
# Run in a fresh extraction, after the pinned Mathlib dependencies are ready.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH BOFFA_PACKAGES
sdk=$(lean --print-prefix)
export PATH="$sdk/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p evidence
run_lake() {
  if [[ "${OUTER_BWRAP:-0}" = 1 ]]; then
    # Supply /run/user on minimal hosts. Lake's own sandbox stays on.
    bwrap --unshare-all --die-with-parent --new-session --ro-bind / / \
      --tmpfs /run --dir /run/user --tmpfs /tmp --dev /dev --proc /proc \
      --bind "$PWD" "$PWD" --chdir "$PWD" "$sdk/bin/lake" "$@"
  else
    "$sdk/bin/lake" "$@"
  fi
}
run_logged() {
  local label=$1 expected=$2 rc=0
  shift 2
  run_lake "$@" >"evidence/$label.log" 2>&1 || rc=$?
  echo "$rc" >"evidence/$label.exit"
  tail -20 "evidence/$label.log"
  [[ "$rc" = "$expected" ]]
}
lean --version
python3 scripts/scan.py
python3 scripts/build.py -j "${JOBS:-3}" | tee evidence/native-build.log
python3 scripts/audit.py | tee evidence/native-audit.log
run_logged comparator 0 comparator --paranoid
bash scripts/negative.sh
run_logged negative 1 comparator --paranoid --solution-from-export=.lake/negative/Negative.ndjson
if [[ "${EXTRA_PROJECT_CHECK:-0}" == 1 ]]; then
  run_logged project-check 0 check --paranoid
fi
python3 scripts/receipts.py
